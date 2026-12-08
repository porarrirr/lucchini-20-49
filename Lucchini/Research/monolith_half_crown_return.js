// Finite checks for the half-crown return obstruction.
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m);};
const range=n=>Array.from({length:n},(_,i)=>i);
const mul=(a,b)=>{let v=0;while(b){if(b&1)v^=a;b>>=1;a<<=1;if(a&4)a^=7;}return v;};
const scale=(c,u)=>mul(c,u&3)|(mul(c,u>>2)<<2);
const det=(u,v)=>mul(u&3,v>>2)^mul(u>>2,v&3);
const parity=x=>{let r=0;while(x){r^=x&1;x>>=1;}return r;};
const tr=x=>x^mul(x,x);
let affine=0,obstructions=0;
for(const w of range(16))for(const z of range(16))for(const f of range(16)){
  const fun=x=>parity(f&x);
  const hit=range(16).some(a=>fun(a)===0&&(z===0||det(w^a,z)===0));
  const line=z!==0&&range(4).every(c=>fun(scale(c,z))===0);
  ok(!hit===(line&&fun(w)===1),"affine obstruction");
  if(!hit){
    obstructions++;
    ok(range(4).slice(1).filter(c=>range(16).every(v=>fun(v)===tr(mul(c,det(v,z))))).length===1,"trace form");
  }
  affine++;
}
let transvections=0;
for(const l of range(16).slice(1))for(const a of range(16))for(const b of range(16)){
  // Mod the line image of h-1, the quotient has dimension one over F4.
  const L=range(4).map(c=>scale(c,l));
  ok(L.some(x=>L.some(y=>det(a^x,b^y)===0)),"transvection conjugacy");
  transvections++;
}
const order=(x,n)=>{let a=1;while(x){x=(2*x)%n;a*=2;}return a;};
let cyclic=0;
for(const n of [2,4,8,16,32,64])for(let step=1;step<n;step*=2)for(const beta of range(n)){
  // A = <step>, A0 = <2 step>; compare beta+A0 with beta+step+A0.
  const alt=range(n/(2*step)).map(i=>(beta+step+2*step*i)%n);
  ok(alt.some(v=>order(v,n)===order(beta,n))===(beta%step!==0),"cyclic parity test");
  cyclic++;
}
console.log(JSON.stringify({affine,obstructions,transvections,cyclic}));
