"use strict";
// Independent certificate replay. No elimination tables or search imports.
// Crown marking matches #93, not #96's generator ordering.
// No global claim from finite list replay. See strategy note.
function requireOk(b,m){if(!b)throw Error(m)}

function bits(x){let a=[];for(let i=0;x;i++,x>>=1n)if(x&1n)a.push(i);return a}

function mod4(x){return ((x%4)+4)%4}

function pop(x){let n=0;while(x){x&=x-1n;n++}return n}

function logWord(n,w){
 const a=new Map(), c=new Map();
 function add(m,k,v){let z=mod4((m.get(k)||0)+v);if(z)m.set(k,z);else m.delete(k)}
 for(const l of w){
  requireOk(Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=n,"invalid letter");
  const j=Math.abs(l)-1,s=Math.sign(l);
  for(const [i,v] of a)if(i!==j)add(c,n+Math.min(i,j)*n+Math.max(i,j),i<j?v*s:-v*s);
  add(a,j,s);
 }
 return new Map([...a,...c]);
}

function dotLog(n,log,dual){
 let x=0;
 for(const [k,c] of log){
  if(k<n){const [v,z]=dual.images[k];x+=c*(2*z-omega(dual,v,v))}
  else {const i=Math.floor((k-n)/n),j=(k-n)%n;const v=dual.images[i][0],w=dual.images[j][0];x+=c*(omega(dual,v,w)-omega(dual,w,v))}
  x=mod4(x);
 }
 return x;
}

function omega(D,v,w){
 let s=0;
 for(const i of bits(v))s+=pop((D.rows[i] | ((D.square>>BigInt(i)&1n)<<BigInt(i)))&w);
 return s%4;
}

function evaluate(D,word){
 let v=0n,z=0,p=0n,h=0n;
 for(const l of word){
  requireOk(Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=D.images.length,"invalid letter");
  const [w,y]=D.images[Math.abs(l)-1];
  z^=y^(omega(D,v,w)&1)^(l<0?(omega(D,w,w)&1):0);
  v^=w;
  h^=(l>0?p:~p)&w;
  p^=w;
 }
 requireOk(v===p,"parity mismatch");
 const q=mod4(omega(D,p,p)+2*omega(D,p,h)+2*omega(D,h,p));
 return {v,z,chi:mod4(2*z-q)};
}

function readDual(s){
 let a=s.trim().split(/\r?\n/).map(l=>l.trim().split(/\s+/));
 const [tag,ds,ns]=a.shift();let d=Number(ds),n=Number(ns);
 requireOk(tag==="crown-central-dual-v1"&&Number.isSafeInteger(d)&&d>=0&&Number.isSafeInteger(n)&&n>0&&a.length===1+d+n,"dual header");
 function mask(xs){let v=0n;for(let i=0;i<xs.length;i++){requireOk(/^[0-9a-fA-F]{1,16}$/.test(xs[i]),"hex mask");v|=BigInt("0x"+xs[i])<<BigInt(64*i)}return v}
 const square=mask(a.shift()),rows=[];
 requireOk(square>>BigInt(d)===0n,"square mask");
 for(let i=0;i<d;i++){let r=mask(a.shift());requireOk(r>>BigInt(i)===0n,"nontriangular row");rows.push(r)}
 const images=a.map(([z,...m])=>{let v=mask(m);requireOk((z==="0"||z==="1")&&v>>BigInt(d)===0n,"generator image");return [v,Number(z)]});
 return {d,square,rows,images};
}

function gf(a,b){let r=0;for(;b;b>>=1){if(b&1)r^=a;a<<=1;if(a&4)a^=7}return r}

function dec(x){return [x&3,(x>>2)&3,(x>>4)&3,(x>>6)&3]}

function enc(a){return a.reduce((s,x,i)=>s|(x<<(2*i)),0)}

function det(x){let [a,b,c,d]=dec(x);return gf(a,d)^gf(b,c)}

function matrix(a,b){let [x,y,z,t]=dec(a),[u,v,w,k]=dec(b);return enc([gf(x,u)^gf(y,w),gf(x,v)^gf(y,k),gf(z,u)^gf(t,w),gf(z,v)^gf(t,k)])}

function crown(){
 const H=Array.from({length:256},(_,i)=>i).filter(x=>det(x)===1);
 requireOk(H.length===60,"SL2 order");
 const id=65,gens=[[id,65],[84,0],[148,0]];
 function act(h,w){let [a,b,c,d]=dec(h),[x,y,z,t]=dec(w);return enc([gf(a,x)^gf(b,y),gf(c,x)^gf(d,y),gf(a,z)^gf(b,t),gf(c,z)^gf(d,t)])}
 function mul(a,b){return [matrix(a[0],b[0]),a[1]^act(a[0],b[1])]}
 const key=q=>q[0]*256+q[1],e=key([id,0]),Q=[[id,0]],idx=new Map([[e,0]]),right=[],tree=new Set();
 for(let i=0;i<Q.length;i++){
  right.push(gens.map((g,j)=>{let q=mul(Q[i],g),k=key(q);if(!idx.has(k)){idx.set(k,Q.length);Q.push(q);tree.add(3*i+j)}return idx.get(k)}));
 }
 requireOk(Q.length===15360,"crown order");
 const left=Q.map(()=>[-1,-1,-1]);
 right.forEach((r,i)=>r.forEach((v,j)=>{requireOk(left[v][j]===-1,"permutation");left[v][j]=i}));
 const chords=new Map();
 for(let i=0;i<3*Q.length;i++)if(!tree.has(i))chords.set(i,chords.size+1);
 requireOk(chords.size===30721,"Schreier rank");
 function walk(start,word,emit=()=>{}){
  requireOk(Number.isSafeInteger(start)&&start>=0&&start<Q.length,"invalid starting vertex");
  let v=start;
  for(const l of word){requireOk(Number.isSafeInteger(l)&&l!==0&&Math.abs(l)<=3,"invalid ambient letter");let j=Math.abs(l)-1;
   if(l>0){emit(3*v+j,1);v=right[v][j]}else{v=left[v][j];emit(3*v+j,-1)}
  }
  return v;
 }
 function power(start,word,bad=true){
  requireOk(Array.isArray(word),"ambient word");
  const q=Q[walk(0,word)],q2=mul(q,q),q4=mul(q2,q2);
  requireOk(key(q4)===e,"not a 2-element of order dividing 4");
  if(bad)requireOk(!(q[0]===id&&det(q[1])!==0),"good translation falsely labelled BAD");
  let w=[],end=start;
  for(let i=0;i<4;i++)end=walk(end,word,(edge,sgn)=>{if(chords.has(edge))w.push(sgn*chords.get(edge))});
  requireOk(end===start,"power is not a loop");
  return w;
 }
 return {n:chords.size,power,Q,walk};
}

function combine(dst,src,k){for(const [i,v] of src){let a=mod4((dst.get(i)||0)+k*v);if(a)dst.set(i,a);else dst.delete(i)}}

function selfTest(){
 let seed=2049;
 function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)}
 let count=0,identity=0,central=0;
 for(let rep=0;rep<300;rep++){
  const n=1+rand(7),d=1+rand(7),D={d,square:BigInt(rand(1<<d)),rows:Array.from({length:d},(_,i)=>BigInt(rand(1<<i))),images:Array.from({length:n},()=>[BigInt(rand(1<<d)),rand(2)])};
  for(let k=0;k<100;k++){
   const w=Array.from({length:rand(35)},()=> (1+rand(n))*(rand(2)?1:-1));
   if(k%3===0)w.push(...w.slice().reverse().map(x=>-x));
   if(k%3===1)w.push(...w.slice());
   const f=evaluate(D,w),L=logWord(n,w);
   requireOk(f.chi===dotLog(n,L,D),"raw doubled-log disagreement");
   if(f.v===0n){requireOk(f.chi===2*f.z,"central value");if(f.z)central++;else identity++}
   count++;
  }
 }
 const D={d:2,square:0n,rows:[0n,1n],images:[[1n,0],[2n,0]]};
 requireOk(evaluate(D,[1,2,-1,-2]).chi===2,"D8 commutator separation");
 requireOk(evaluate(D,[1,1]).chi===0,"D8 square");
 const n=2,w=[1,2,1,2],L=logWord(n,w),sum=new Map();
 combine(sum,L,1);combine(sum,L,3);requireOk(sum.size===0,"mod4 cancellation");
 const G=crown();
 requireOk(G.Q.length===15360&&G.n===30721,"graph");
 const target=G.power(0,[1],false);requireOk(target.length>0,"target");
 let good=0;
 for(const [h,v] of G.Q)if(h===65&&det(v)!==0)good++;
 requireOk(good===180,"good translation count");
 let reject=false;try{G.power(0,[1])}catch(e){reject=true}requireOk(reject,"BAD validation");
 return {count,identity,central,rank:G.n,order:G.Q.length,targetLength:target.length,goodTranslations:good};
}

async function main(){
 const fs=require("node:fs"), readline=require("node:readline");
 const [mode,path,dualPath,...extra]=process.argv.slice(2);
 if(mode==="--self-test"&&!path){console.log(JSON.stringify(selfTest()));return}
 requireOk(!extra.length&&path&&(mode==="--member"&&!dualPath||mode==="--restricted-separator"&&dualPath),"usage: --self-test | --member rows.jsonl | --restricted-separator words.jsonl sample.dual");
 const G=crown(), target=G.power(0,[1],false);
 const stream=readline.createInterface({input:fs.createReadStream(path),crlfDelay:Infinity});
 let count=0;
 if(mode==="--member"){
  const residual=logWord(G.n,target);
  for await(const line of stream){
   const row=JSON.parse(line);
   requireOk(Array.isArray(row)&&row.length===3,"expected [coefficient,start,word]");
   const [k,start,word]=row;
   requireOk(Number.isInteger(k)&&k>=1&&k<=3,"invalid coefficient");
   combine(residual,logWord(G.n,G.power(start,word)),-k);count++;
  }
  requireOk(!residual.size,"raw log residual nonzero: "+residual.size+" coordinates");
  console.log("VERIFIED raw mod-4 membership using "+count+" genuine factors");
 }else{
  const D=readDual(fs.readFileSync(dualPath,"utf8"));
  requireOk(D.images.length===G.n,"Schreier rank mismatch");
  const t=evaluate(D,target);
  requireOk(t.v===0n&&t.z===1&&t.chi===2,"target not separated");
  for await(const line of stream){
   const row=JSON.parse(line);
   requireOk(Array.isArray(row)&&row.length===2,"expected [start,word]");
   const f=evaluate(D,G.power(...row));
   requireOk(f.v===0n&&f.z===0&&f.chi===0,"separator rejects genuine factor "+count);
   count++;
  }
  console.log("VERIFIED restricted separator: "+count+" genuine factors; target value 2. NOT global coverage.");
 }
}

if(require.main===module)main().catch(e=>{console.error(e.message);process.exitCode=1});
module.exports={crown,logWord,dotLog,evaluate,readDual,selfTest};
