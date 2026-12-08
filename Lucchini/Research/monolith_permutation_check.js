"use strict";

function check(){
 const id=[0,1,2,3,4], ps=[];
 const comb=(x,y)=>x.map(i=>y[i]);
 function perm(pre,rem){if(!rem.length){let inversions=0;for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)if(pre[i]>pre[j])inversions++;let a=pre,n=1;while(a.some((x,i)=>x!==i)){a=comb(a,pre);n++}ps.push({s:pre,par:inversions%2,n});return;}for(const x of rem)perm([...pre,x],rem.filter(y=>y!==x));}
 perm([],id);
 const ev=ps.filter(x=>!x.par), orders=new Map(ps.map(x=>[x.s.join(""),x.n]));
 const vp=(n,p)=>{let e=0;while(n%p===0){n/=p;e++}return e;}, gcd=(a,b)=>b?gcd(b,a%b):a;
 if(ps.length!==120||ev.length!==60)throw Error("unexpected coverage");
 const out={};
 for(const p of [2,3,5]){
  const inner=Math.max(...ev.map(x=>vp(x.n,p))), outer=Math.max(...ps.filter(x=>x.par).map(x=>vp(x.n,p)));
  let base=0,swap=0;
  for(const a of ev)for(const b of ev){
   base=Math.max(base,vp(a.n*b.n/gcd(a.n,b.n),p));
   swap=Math.max(swap,vp(2*orders.get(comb(a.s,b.s).join("")),p));
  }
  if(base!==inner||swap!==inner+vp(2,p))throw Error("cycle return formula mismatch");
  out[p]={inner,outer,base,swap};
 }
 if(out[2].outer<=out[2].inner)throw Error("outer return diagnostic failed");
 return {s5:ps.length,wreath:2*ev.length**2,valuations:out};
}

console.log(JSON.stringify(check()));
