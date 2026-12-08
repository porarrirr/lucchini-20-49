"use strict";
// Quotient-only: no wreath payload or Lean dependency.
function compile(Q) {
  const {n, gens, mul, inv, bad, linearCodes}=Q;
  const key=x=>[x&255,linearCodes[x>>>8]];
  const digit=(t,i)=>(t>>>(2*i))&3;
  const fmul=(a,b)=>{
    let r=(b&1?a:0)^(b&2?a<<1:0);
    if(r&4)r^=7;
    return r;
  };
  const d=(a,b,c,e)=>fmul(a,c)^fmul(b,e);
  const pack=(...p)=>p.reduce((n,x,i)=>n|(x<<(2*i)),0);
  const mkey=([u,h],[v,k])=>{
    const a=digit(h,0),b=digit(h,1),c=digit(h,2),e=digit(h,3);
    const y=[0,1,2,3].map(i=>digit(v,i)),z=[0,1,2,3].map(i=>digit(k,i));
    return [u^pack(d(a,b,y[0],y[1]),d(c,e,y[0],y[1]),d(a,b,y[2],y[3]),d(c,e,y[2],y[3])),
      pack(d(a,b,z[0],z[2]),d(a,b,z[1],z[3]),d(c,e,z[0],z[2]),d(c,e,z[1],z[3]))];
  };
  const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
  const ident=[0,65];
  const isBad=k=>{
    const square=mkey(k,k);
    return eq(mkey(square,square),ident)&&
      !(k[1]===65 && d(digit(k[0],0),digit(k[0],1),digit(k[0],3),digit(k[0],2))!==0);
  };
  const G=gens.map(key);
  const word=(ls)=>ls.reduce((x,j)=>mul(x,gens[j]),0);
  const wordKey=(ls)=>ls.reduce((x,j)=>mkey(x,G[j]),ident);
  const paths=new Array(n);paths[0]=[];
  const todo=[0];
  for(let i=0;i<todo.length;i++)for(let j=0;j<3;j++){
    const x=mul(todo[i],gens[j]);
    if(paths[x]===undefined){paths[x]=[...paths[todo[i]],j];todo.push(x);}
  }
  if(todo.length!==n)throw Error("positive word generation");
  const rows=new Array(n).fill(null);
  let checks=0,maxWord=0,maxRep=0;
  bad.forEach((r,i)=>{
    if(r===0||!isBad(key(r))||rows[r]!==null)throw Error("bad representative");
    const orbit=[r];rows[r]=[i,[]];maxRep=Math.max(maxRep,paths[r].length);
    for(let k=0;k<orbit.length;k++)for(let j=0;j<3;j++){
      const y=orbit[k], x=mul(mul(gens[j],y),inv(gens[j]));
      if(rows[x]===null){rows[x]=[i,[j,...rows[y][1]]];orbit.push(x);}
      if(rows[x][0]!==i)throw Error("orbit overlap");
    }
  });
  for(let x=0;x<n;x++){
    const k=key(x), row=rows[x], needed=x!==0&&isBad(k);
    if((row!==null)!==needed)throw Error("full cover "+x);
    if(!needed)continue;
    const [i,w]=row,r=bad[i], s=word(w), sk=wordKey(w);
    if(!eq(sk,key(s))||!eq(wordKey(paths[r]),key(r)))throw Error("independent sparse key");
    // x=s*r*s^-1, checked without inverse in either arithmetic.
    if(mul(x,s)!==mul(s,r)||!eq(mkey(k,sk),mkey(sk,key(r))))throw Error("conjugacy "+x);
    checks++;maxWord=Math.max(maxWord,w.length);
  }
  if(checks!==3915||bad.length!==21)throw Error("wrong count");
  const sample=rows.findIndex((r,x)=>r&&r[1].length&&bad[r[0]]!==x);
  const swapped=bad.find(r=>r!==bad[rows[sample][0]]);
  const sj=wordKey(rows[sample][1]);
  if(eq(mkey(key(sample),sj),mkey(sj,key(swapped))))throw Error("wrong class not caught");
  const encode=w=>w.reduceRight((n,j)=>4*n+j+1,0);
  return {summary:{checkedKeys:n,checks,classCount:bad.length,maxWord,maxRep,wrongClassRejected:true},
    complementCodes:linearCodes,representatives:bad.map(r=>[key(r),encode(paths[r])]),
    table:rows.map(r=>r===null?0:32*encode(r[1])+r[0]+1)};
}
if(typeof module!=="undefined"&&require.main===module){
  const Q=require(require("node:path").resolve(process.argv[2])).buildQ();
  const out=compile(Q);
  console.log(JSON.stringify(process.argv.includes("--table")?out:out.summary));
}
if(typeof module!=="undefined")module.exports={compile};
