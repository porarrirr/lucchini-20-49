// Independent finite-group regression; not a calculation of the full crown.
function check(){
const pairs=n=>Array.from({length:n},(_,i)=>Array.from({length:n-i-1},(_,j)=>[i,i+j+1])).flat();
let seed=2049;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
const assert=(v,msg)=>{if(!v)throw Error(msg);};
let checks=0,strict=0,cases=0;
for(const n of [2,3]){
 const ps=pairs(n),k=ps.length;
 const zero=()=>Array(n+k).fill(0);
 const mul=(x,y,m)=>x.map((a,i)=>i<n?(a+y[i])%m:(a+y[i]+m/2*8-x[ps[i-n][1]]*y[ps[i-n][0]]% (m/2))%(m/2));
 const pow=(x,e,m)=>{let a=zero();for(let j=0;j<e;j++)a=mul(a,x,m);return a;};
 const key=x=>x.join(",");
 const close=(seeds,m)=>{let out=[zero()],seen=new Set([key(out[0])]);for(let i=0;i<out.length;i++)for(const s of seeds){let a=mul(out[i],s,m),q=key(a);if(!seen.has(q)){seen.add(q);out.push(a);}}return seen;};
 const normal=(S,e,m)=>{let rows=[];for(const s of S){rows.push(pow(s,e,m));for(let i=0;i<n;i++){let a=zero();for(let j=0;j<k;j++){const [u,v]=ps[j];a[n+j]=((e*((u===i?s[v]:0)-(v===i?s[u]:0)))%(m/2)+m/2)%(m/2);}rows.push(a);}}return close(rows,m);};
 const span=rows=>{let out=new Set([0]);for(let r of rows)for(let a of [...out])out.add(a^r);return out;};
 for(let d=0;d<=n;d++){
  const u=n-d,dp=pairs(d),up=pairs(u),dd=d+dp.length;
  const bit=(arr)=>arr.reduce((a,b,i)=>a|((b&1)<<i),0);
  const gamma=a=>[...a,...pairs(a.length).map(([i,j])=>a[i]*a[j])];
  const row=s=>{const a=s.slice(0,d).map(v=>v&1);const z=[...s.slice(d,n).map(v=>v/2),...up.map(([i,j])=>s[n+ps.findIndex(([x,y])=>x===i+d&&y===j+d)])];return bit([...gamma(a),...z]);};
  const row1=s=>{const a=s.slice(0,d);const z=[...s.slice(d,n).map(v=>v/2),...up.map(([i,j])=>s[n+ps.findIndex(([x,y])=>x===i+d&&y===j+d)])];return bit([...a,...z]);};
  const trial=S=>{cases++;const G=normal(S,2,8),H=normal(S,1,4),B=span(S.map(row)),B1=span(S.map(row1));
   const ws=Array.from({length:32},()=>Array.from({length:n+k},(_,i)=>rand(i<n?8:4)));
   for(let w of ws){const target=pow(w,4,8),t1=pow(w.map((v,i)=>v%(i<n?4:2)),2,4),uvec=w.slice(d,n).map(x=>x&1);const a=bit(gamma(uvec));
    const yes=G.has(key(target)),yes1=H.has(key(t1));assert(yes===B.has(a<<dd),"D2 mismatch");assert(yes1===B1.has(a<<d),"D1 mismatch");assert(!yes||yes1,"nesting failed");strict+=Number(yes1&&!yes);checks++;
   }
  };
  for(let rep=0;rep<40;rep++){
   let S=[];for(let i=0;i<d;i++){let s=Array.from({length:n+k},(_,j)=>j<n?2*rand(4):rand(4));s[i]++;S.push(s);}
   for(let j=0;j<rand(6);j++){S.push(Array.from({length:n+k},(_,i)=>i<n?(i<d?rand(8):2*rand(4)):rand(4)));}
   trial(S);
  }
  if(n===3&&d===2)trial([[1,0,0,0,0,0],[0,1,0,0,0,0],[1,1,2,0,0,0]]);
 }
}
assert(strict>0,"no strict cases");
return {cases,checks,strict};
}
console.log(check());
