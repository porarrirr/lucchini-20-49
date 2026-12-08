// Exact finite check of the single-return support compression step.
// Run: node Lucchini/Research/monolith_single_cycle_compression.js
"use strict";
const fail=(x,msg)=>{if(!x)throw Error(msg);};
const unpack=n=>[n&3,(n>>2)&3,(n>>4)&3];
const dot=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0)&3;
const wt=n=>(n&1)+((n>>1)&1)+((n>>2)&1);
const all=Array.from({length:64},(_,i)=>unpack(i));
const mask=v=>v.reduce((s,n,i)=>s|((n&1)<<i),0);
let checks=0,strictRankTwo=0;
for(const r of [1,2])for(let ix=0;ix<(r===1?64:4096);ix++){
  const rows=[all[ix&63],...(r===2?[all[ix>>6]]:[])];
  const target=v=>rows.reduce((s,x,i)=>s|(dot(x,v)<<(2*i)),0);
  const best=Array(4**r).fill(100);
  for(const v of all){const j=target(v);best[j]=Math.min(best[j],wt(mask(v)));}
  for(const v of all){
    const s=best[target(v)];
    fail(s<=r,"return could not be retained with enough omitted components");
    if(r===2&&s===2)strictRankTwo++;
    checks++;
  }
}
fail(strictRankTwo>0,"missing tests showing rank one is insufficient with two coordinates");
console.log(JSON.stringify({checks,strictRankTwo}));
