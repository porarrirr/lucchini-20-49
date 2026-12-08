// Exhaustive rank-two, scalar-center controls; not a crown replay.
function regression(){
  let count=0, products=0, assoc=0;
  const assert=(b)=>{if(!b)throw Error("failed")};
  let seed=2049; const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  for(let b=2;b<=4;b++){
    const m=2**b, n=m/2;
    for(let mask=0;mask<16;mask++){
      const O=(a,c)=>((mask&1)*a[0]*c[0]+((mask>>1)&1)*a[0]*c[1]+((mask>>2)&1)*a[1]*c[0]+((mask>>3)&1)*a[1]*c[1]);
      const mul=(a,c,M)=>[(a[0]+c[0])%M,(a[1]+c[1])%M,(a[2]+c[2]+O(a,c))%M];
      const pow=(a,k)=>[k*a[0]%m,k*a[1]%m,(k*a[2]+k*(k-1)/2*O(a,a))%m];
      const red=a=>a.map(x=>x%2);
      const eq=(a,c)=>a.every((v,i)=>v===c[i]);
      const zero=[0,0,0];
      const fast=(a,k)=>{let r=zero;while(k){if(k%2)r=mul(r,a,m);a=mul(a,a,m);k=Math.floor(k/2)}return r};
      for(let i=0;i<m;i++)for(let j=0;j<m;j++)for(let z=0;z<m;z++){
        const a=[i,j,z];
        assert(eq(pow(a,n),fast(a,n)));
        assert(eq(pow(a,n),zero)===eq(red(a),zero));
        assert(eq(pow(a,2*m),zero));
        count++;
      }
      for(let k=0;k<100;k++){
        const a=[rnd(m),rnd(m),rnd(m)],c=[rnd(m),rnd(m),rnd(m)],d=[rnd(m),rnd(m),rnd(m)];
        assert(eq(red(mul(a,c,m)),mul(red(a),red(c),2)));products++;
        assert(eq(mul(mul(a,c,m),d,m),mul(a,mul(c,d,m),m)));assoc++;
      }
    }
  }
  return {powerChecks:count,reductionChecks:products,associativityChecks:assoc};
}
console.log(JSON.stringify(regression()));
