// Independent original-word certificate checker; no search solver imported.
const api = (function certificateModule() {
  "use strict";
  const ok=(b,msg="invalid certificate")=>{if(!b)throw Error(msg)};
  const mod=(x,m)=>(x%m+m)%m;
  const zeros=n=>Array(n).fill(0);
  const inverse=w=>w.slice().reverse().map(x=>-x);
  const power=(w,k)=>Array.from({length:k},()=>w).flat();
  function crown(marking="96"){
    const fm=(a,b)=>{let r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&4)a^=7}return r};
    const mm=(a,b)=>[fm(a[0],b[0])^fm(a[1],b[2]),fm(a[0],b[1])^fm(a[1],b[3]),fm(a[2],b[0])^fm(a[3],b[2]),fm(a[2],b[1])^fm(a[3],b[3])];
    const H=[[1,0,0,1]];
    for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++)
      if((fm(a,d)^fm(b,c))===1&&[a,b,c,d].join()!=="1,0,0,1")H.push([a,b,c,d]);
    const idx=new Map(H.map((a,i)=>[a.join(),i]));
    const hm=H.map(a=>H.map(b=>idx.get(mm(a,b).join())));
    const act=H.map(([a,b,c,d])=>Array.from({length:256},(_,w)=>{
      const x=w&3,y=w>>2&3,z=w>>4&3,t=w>>6&3;
      return (fm(a,x)^fm(b,y))|((fm(c,x)^fm(d,y))<<2)|((fm(a,z)^fm(b,t))<<4)|((fm(c,z)^fm(d,t))<<6);
    }));
    const mul=(x,y)=>(hm[x>>8][y>>8]<<8)|((x&255)^act[x>>8][y&255]);
    const ord=x=>{let p=x,k=1;while(p){p=mul(p,x);++k;ok(k<=15360)}return k};
    let gen;
    outer:for(let a=1;a<60;a++)if(ord(a*256)===3)for(let b=1;b<60;b++)if(ord(b*256)===5){
      let s=new Set([0]),queue=[0];
      for(const h of queue)for(const j of [a,b])if(!s.has(hm[h][j])){s.add(hm[h][j]);queue.push(hm[h][j])}
      if(s.size===60){gen=[a*256,b*256,65];break outer}
    }
    ok(gen&&H.length===60);
    const good=x=>x>>8===0 && (fm(x&3,x>>6&3)^fm(x>>2&3,x>>4&3))!==0;
    const bad=x=>[1,2,4].includes(ord(x))&&!good(x);
    if(marking==="93"){
      // #93 uses translation first, fixed matrices encoded as 84 and 148,
      // and BFS vertex numbers, unlike #96's raw element numbers.
      const dec=n=>Array.from({length:4},(_,i)=>n>>(2*i)&3);
      const raw=[65,idx.get(dec(84).join())<<8,idx.get(dec(148).join())<<8];
      const ids=[0],back=new Map([[0,0]]);
      for(const q of ids)for(const g of raw){const v=mul(q,g);if(!back.has(v)){back.set(v,ids.length);ids.push(v)}}
      ok(ids.length===15360);
      return graph(15360,raw.map(x=>back.get(x)),(x,y)=>back.get(mul(ids[x],ids[y])),x=>bad(ids[x]),1);
    }
    ok(marking==="96","unknown marking");
    return graph(15360,gen,mul,bad,3);
  }
  function graph(N,gen,mul,bad,target){
    const d=gen.length;
    const gi=gen.map(g=>{for(let x=0;x<N;x++)if(mul(g,x)===0)return x;throw Error("inverse")});
    const paths=Array(N).fill(null),tree=new Set(),queue=[0];
    paths[0]=[];
    for(const q of queue)for(let j=0;j<d;j++){const v=mul(q,gen[j]);if(paths[v]===null){paths[v]=paths[q].concat(j+1);tree.add(q*d+j);queue.push(v)}}
    ok(queue.length===N,"marking not generating");
    const chords=[],coord=Array(N*d).fill(-1);
    for(let e=0;e<N*d;e++)if(!tree.has(e)){coord[e]=chords.length;chords.push(e)}
    const basis=chords.map(e=>paths[Math.floor(e/d)].concat(e%d+1,inverse(paths[mul(Math.floor(e/d),gen[e%d])])));
    function trace(w,start=0){
      ok(Array.isArray(w));let q=start,out=[];
      for(const g of w){ok(Number.isSafeInteger(g)&&g!==0&&Math.abs(g)<=d,"bad free letter");
        let j=Math.abs(g)-1,e;
        if(g>0){e=q*d+j;q=mul(q,gen[j])}else{q=mul(q,gi[j]);e=q*d+j}
        if(coord[e]>=0)out.push((coord[e]+1)*Math.sign(g));
      }
      return {q,out};
    }
    return {N,gen,mul,bad,target,paths,basis,trace,n:chords.length,chords,coord,queue};
  }
  function sparseAdd(a,key,x,m){let y=mod((a.get(key)||0)+x,m);if(y)a.set(key,y);else a.delete(key)}
  function same(a,b){return a.size===b.size&&[...a].every(([k,v])=>b.get(k)===v)}
  function raw120(word){
    const a=new Map(),b=new Map();
    for(const l of word){const i=Math.abs(l)-1,s=Math.sign(l);
      for(const [j,v] of a)if(j>i)sparseAdd(b,`${i},${j}`,s*v,2);
      sparseAdd(a,i,s,4);
    }
    return [a,b];
  }
  function rawLog(word){
    const a=new Map(),b=new Map();
    for(const l of word){const i=Math.abs(l)-1,s=Math.sign(l);
      for(const [j,v] of a)if(j!==i)sparseAdd(b,`${Math.min(i,j)},${Math.max(i,j)}`,s*v*(j>i?1:-1),4);
      sparseAdd(a,i,s,4);
    }
    return [a,b];
  }
  function loop(G,w){const t=G.trace(w);ok(t.q===0,"non-kernel word");return t.out}
  function member(G,C){
    ok(C.mode===120||C.mode===240);ok(Array.isArray(C.terms));
    const x=[G.target],m=4;
    const target=loop(G,power(x,m));
    const sum=[new Map(),new Map()];let product=[];
    for(const item of C.terms){
      const {word,coefficient}=item;
      ok(Number.isSafeInteger(coefficient)&&coefficient>=0&&coefficient<4,"coefficient must be 0..3");
      ok(G.bad(G.trace(word).q),"not a forbidden fiber");
      const r=loop(G,power(word,4));
      if(C.mode===120)for(let i=0;i<coefficient;i++)for(const letter of r)product.push(letter);
      else rawLog(r).forEach((a,i)=>{for(const [k,v] of a)sparseAdd(sum[i],k,v*coefficient,4)});
    }
    const result=C.mode===120?raw120(product):sum;
    const expected=C.mode===120?raw120(target):rawLog(target);
    return same(result[0],expected[0])&&same(result[1],expected[1]);
  }
  // Row span over Z/2 or Z/4. Pivots are powers of two; torsion tails
  // must be reinserted. Rows are retained in their actual module, not mod 2.
  function span(M,d){
    const piv=Array(d).fill(null);
    function add(v){
      v=v.slice();
      for(let i=0;i<d;i++){
        if(!v[i])continue;
        let p=M===4&&v[i]===2?2:1;
        if(piv[i]&&v[i]%piv[i][i]===0){
          const k=v[i]/piv[i][i],r=piv[i];
          for(let j=i;j<d;j++)v[j]=mod(v[j]-k*r[j],M);
          continue;
        }
        const u=v[i]===3?3:1;
        for(let j=i;j<d;j++)v[j]=mod(u*v[j],M);
        const old=piv[i];piv[i]=v;
        if(old)add(old);
        if(p>1)add(v.map(x=>mod(x*(M/p),M)));
        return;
      }
    }
    return {add,rows:()=>piv.filter(Boolean)};
  }
  function collector(C,n){
    const M=C.mode===120?2:4;
    const B=C.bilinear;ok(Array.isArray(B));const d=B.length;
    const valid=x=>Number.isSafeInteger(x)&&x>=0&&x<M;
    ok(B.every(r=>Array.isArray(r)&&r.length===d&&r.every(valid)),"invalid bilinear form");
    if(C.mode===240)for(let i=0;i<d;i++){ok(B[i][i]===0,"not alternating");for(let j=0;j<d;j++)ok(mod(B[i][j]+B[j][i],M)===0,"not alternating")}
    ok(Array.isArray(C.labels)&&C.labels.length===n,"wrong Schreier label count");
    ok(C.labels.every(r=>Array.isArray(r)&&r.length===d+1&&r.every(valid)),"invalid label");
    const one=zeros(d+1);
    function bil(a,b){let v=0;for(let i=0;i<d;i++)if(a[i])for(let j=0;j<d;j++)if(b[j])v=mod(v+a[i]*B[i][j]*b[j],M);return v}
    function mul(a,b){const v=zeros(d+1);for(let i=0;i<d;i++)v[i]=mod(a[i]+b[i],M);v[d]=mod(a[d]+b[d]+bil(a,b),M);return v}
    function inv(a){let v=a.map(x=>mod(-x,M));v[d]=mod(v[d]+bil(a,a),M);return v}
    const neg=C.labels.map(inv);
    function evalChords(w){let a=one;for(const i of w)a=mul(a,i>0?C.labels[i-1]:neg[-i-1]);return a}
    return {M,d,one,mul,inv,evalChords};
  }
  function nonmember(G,C,progress=()=>{}){
    ok(C.mode===120||C.mode===240);
    const K=collector(C,G.n),{M,d,one,mul,evalChords}=K;
    const val=(w,q)=>evalChords(G.trace(w,q).out);
    const target=val(power([G.target],4),0);
    // For 120, this is an actual homomorphism on the free relation kernel.
    // For 240, its final coordinate is a linear character of doubled logs.
    if(C.mode===120?target.every(x=>!x):target[d]===0)return false;
    const checkZero=a=>C.mode===120?a.every(x=>!x):a[d]===0;
    let fibers=0,genChecks=0,pairChecks=0;
    for(let q=0;q<G.N;q++)if(G.bad(q)){
      let v=q,k=1;while(v){v=G.mul(v,q);++k;ok(k<=4)}
      const t=G.paths[q],positions=[],constants=[];v=0;
      for(let i=0;i<k;i++){positions.push(v);constants.push(val(t,v));v=G.mul(v,q)}
      const P=h=>{
        let a=one;for(let i=0;i<k;i++){a=mul(a,h[i]);a=mul(a,constants[i])}
        let z=one;for(let j=0;j<4/k;j++)z=mul(z,a);return z;
      };
      const unit=positions.map(()=>one),base=P(unit);
      if(!checkZero(base))return false;
      const A=span(M,d*k);
      for(const r of G.basis){
        const h=positions.map(v=>val(r,v));
        if(!checkZero(P(h)))return false;
        ++genChecks;A.add(h.flatMap(x=>x.slice(0,d)));
      }
      const rows=A.rows().map(v=>positions.map((_,i)=>v.slice(i*d,(i+1)*d).concat(0)));
      const values=rows.map(P);
      for(let i=0;i<rows.length;i++)for(let j=0;j<rows.length;j++){
        const h=rows[i].map((x,k)=>mul(x,rows[j][k]));
        const defect=mod(P(h)[d]-values[i][d]-values[j][d]+base[d],M);
        if(defect)return false;
        ++pairChecks;
      }
      ++fibers;if(fibers%100===0)progress({fibers,genChecks,pairChecks});
    }
    progress({fibers,genChecks,pairChecks});return true;
  }
  function verify(G,C,progress){
    ok(C.kind==="member"||C.kind==="nonmember","unknown certificate kind");
    return C.kind==="member"?member(G,C):nonmember(G,C,progress);
  }
  function selftest(){
    const G=graph(2,[1,0],(a,b)=>a^b,q=>q===0,1);
    const T=graph(2,[1,0],(a,b)=>a^b,()=>true,1);
    const goodIndex=G.trace([1,1]).out[0]-1;
    ok(G.n===3&&goodIndex>=0);
    const labels=G.basis.map((_,i)=>[i===goodIndex?1:0,0]);
    const c={kind:"nonmember",mode:120,bilinear:[[1]],labels};
    ok(verify(G,c));ok(!verify(T,c));
    const c2={kind:"nonmember",mode:240,bilinear:[[0]],labels:G.basis.map((_,i)=>[0,i===goodIndex?1:0])};
    ok(verify(G,c2));ok(!verify(T,c2));
    for(const mode of [120,240]){
      ok(verify(T,{kind:"member",mode,terms:[{word:[1],coefficient:1}]}));
      ok(!verify(T,{kind:"member",mode,terms:[{word:[2],coefficient:1}]}));
      let rejected=false;try{verify(G,{kind:"member",mode,terms:[{word:[1],coefficient:1}]})}catch(e){rejected=true}ok(rejected);
    }
    let seed=204903;const rand=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>16)%m};
    let tests=0;
    for(const M of [2,4])for(let d=1;d<=4;d++)for(let trial=0;trial<100;trial++){
      const vs=Array.from({length:5},()=>Array.from({length:d},()=>rand(M)));
      const A=span(M,d);vs.forEach(v=>A.add(v));
      const enumerate=rs=>{let s=new Map([[zeros(d).join(),zeros(d)]]);for(const r of rs){let t=new Map();for(const v of s.values())for(let k=0;k<M;k++){let x=v.map((a,i)=>mod(a+k*r[i],M));t.set(x.join(),x)}s=t}return s};
      ok(same(new Map([...enumerate(vs).keys()].map(x=>[x,1])),new Map([...enumerate(A.rows()).keys()].map(x=>[x,1]))),"span mismatch");++tests;
    }
    // Independently enumerate every relation-kernel image in K^k on a tiny
    // quotient, and compare the polynomial checker (including false cases).
    let bruteTests=0;
    for(const mode of [120,240])for(let trial=0;trial<120;trial++){
      const M=mode===120?2:4,d=2;
      const b=rand(M),B=mode===120?[[rand(M),b],[rand(M),rand(M)]]:[[0,b],[mod(-b,M),0]];
      const Q=graph(2,[1,0],(a,b)=>a^b,q=>trial%3===0||q===0,1);
      const C={kind:"nonmember",mode,bilinear:B,labels:Q.basis.map(()=>Array.from({length:d+1},()=>rand(M)))};
      const K=collector(C,Q.n),val=(w,v)=>K.evalChords(Q.trace(w,v).out);
      const z=val([1,1,1,1],0);
      const zero=a=>mode===120?a.every(x=>!x):a[d]===0;
      let expected=!zero(z);
      if(expected)for(let q=0;q<2;q++)if(Q.bad(q)){
        const k=q?2:1,ps=q?[0,1]:[0],t=Q.paths[q];
        const gens=Q.basis.map(r=>ps.map(v=>val(r,v)));
        const id=ps.map(()=>K.one),seen=new Set([id.flat().join()]),todo=[id];
        for(const h of todo){
          let a=K.one;for(let i=0;i<k;i++)a=K.mul(K.mul(a,h[i]),val(t,ps[i]));
          let p=K.one;for(let j=0;j<4/k;j++)p=K.mul(p,a);
          if(!zero(p)){expected=false;break}
          for(const g of gens){const r=h.map((a,i)=>K.mul(a,g[i])),key=r.flat().join();if(!seen.has(key)){seen.add(key);todo.push(r)}}
        }
        if(!expected)break;
      }
      ok(verify(Q,C)===expected,"negative checker disagrees with enumeration");++bruteTests;
    }
    const Q=crown();ok(Q.n===30721&&Q.gen[2]===65);
    let bad=0;for(let q=0;q<Q.N;q++)if(Q.bad(q))bad++;
    ok(bad===3916);
    return {spanTests:tests,bruteTests,crownRank:Q.n,forbidden:bad,generators:Q.gen};
  }
  return {crown,verify,selftest};
})();
if (require.main === module) {
  if (process.argv[2] === '--self-test') console.log(JSON.stringify(api.selftest()));
  else {
    const c = JSON.parse(require('fs').readFileSync(process.argv[2], 'utf8'));
    const result = api.verify(api.crown(c.marking || '96'), c, x => console.error(JSON.stringify(x)));
    console.log(result ? 'CERTIFICATE ACCEPTED' : 'CERTIFICATE REJECTED');
    process.exitCode = result ? 0 : 1;
  }
}
module.exports = api;
