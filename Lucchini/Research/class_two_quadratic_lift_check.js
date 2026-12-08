// Exact finite reference regression for the normalized quadratic-lift criterion.
// No actual SL2(4) crown computation. Node.js or V8; no dependencies.
function run() {
  "use strict";
  const n=3, pairs=[[0,1],[0,2],[1,2]];
  const id=()=>[0,0,0,0,0,0];
  const gen=i=>{let x=id();x[i]=1;return x};
  function mul(x,y,m) {
    const z=id(), c=m/2;
    for(let i=0;i<n;i++) z[i]=(x[i]+y[i])%m;
    for(let l=0;l<3;l++){const [i,j]=pairs[l];z[3+l]=(x[3+l]+y[3+l]+x[j]*y[i])%c;}
    return z;
  }
  function pow(x,k,m){let z=id();while(k--)z=mul(z,x,m);return z}
  function conjugate(x,g,m){return mul(mul(g,x,m),pow(g,m-1,m),m)}
  function key(x){return x.join(",")}
  function closure(seeds,m,square) {
    const rows=[];
    for(let s of seeds){
      s=s.map((v,i)=>v%(i<3?m:m/2));
      if(square)s=pow(s,2,m);
      rows.push(s);
      for(let i=0;i<n;i++)rows.push(conjugate(s,gen(i),m));
    }
    const out=[id()], seen=new Set([key(out[0])]);
    for(let i=0;i<out.length;i++)for(const r of rows){
      const z=mul(out[i],r,m), k=key(z);
      if(!seen.has(k)){seen.add(k);out.push(z);}
    }
    return seen;
  }
  function row(s,k,quadratic){
    let v=0, p=0;
    if(quadratic)for(const [i,j] of pairs)if(j<k){v|=((s[i]&1)&(s[j]&1))<<p++;}
    for(let i=k;i<n;i++){if(s[i]&1)throw Error("bad parity");v|=((s[i]>>1)&1)<<p++;}
    for(let l=0;l<3;l++)if(pairs[l][0]>=k)v|=(s[3+l]&1)<<p++;
    return v;
  }
  function span(rows){const p=new Array(9).fill(0); for(let x of rows){for(let i=8;i>=0;i--)if((x>>i)&1){if(!p[i]){p[i]=x;break;}x^=p[i];}}return x=>{for(let i=8;i>=0;i--)if((x>>i)&1)x^=p[i];return x===0;};}
  let seed=2049;
  function rand(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>16)%m;}
  const targets=[];
  for(let a=0;a<8;a+=2)for(let b=0;b<8;b+=2)for(let c=0;c<8;c+=2)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++)targets.push([a,b,c,d,e,f]);
  let cases=0,checks=0,strict=0,yes=0,no=0;
  function test(S,k){
    cases++;
    const old=closure(S,4,false), actual=closure(S,8,true);
    const expanded=S.flatMap(s=>[s,...Array.from({length:n},(_,i)=>conjugate(s,gen(i),8))]);
    const pred1=span(expanded.map(s=>row(s,k,false)));
    const pred2=span(expanded.map(s=>row(s,k,true)));
    for(const t of targets){
      const q1=old.has(key(t.map((v,i)=>v%(i<3?4:2)))),q2=actual.has(key(pow(t,2,8)));
      if(pred1(row(t,k,false))!==q1||pred2(row(t,k,true))!==q2)throw Error("criterion mismatch");
      if(q2&&!q1)throw Error("nesting mismatch");
      if(q1&&!q2)strict++;
      if(q2)yes++;else no++;
      checks+=2;
    }
  }
  for(let k=0;k<=3;k++)for(let i=0;i<12;i++){
    const S=Array.from({length:k},(_,j)=>gen(j));
    for(let j=0;j<rand(7);j++)S.push(Array.from({length:6},(_,l)=>l<3?(l<k?rand(8):2*rand(4)):rand(4)));
    test(S,k);
  }
  // Square target with t killed in exponent 120 but t^2 surviving in exponent 240.
  const special=[gen(0),gen(1),[1,1,2,0,0,0]], t=[0,0,2,0,0,0];
  if(!closure(special,4,false).has(key(t)) || closure(special,8,true).has(key(pow(t,2,8))))throw Error("counterexample failed");
  test(special,2);
  if(!yes||!no||!strict)throw Error("insufficient regression coverage");
  return {cases,checks,strict,yes,no,squareTargetCounterexample:true};
}
console.log(JSON.stringify(run()));
