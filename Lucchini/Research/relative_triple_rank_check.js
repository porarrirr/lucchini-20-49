"use strict";
// Exact binary linear algebra, not a group-library search or Lean verification.
function check() {
  function test(f,poly) {
    const q=1<<f,n=4*f,idx=Array.from({length:n},()=>Array(n).fill(-1));let w=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)idx[i][j]=idx[j][i]=w++;
    const N=w*n, rows=new Map();
    function mul(a,b){let c=0;while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&q)a^=poly;}return c;}
    function enc(a,b,c,d){return a|(b<<f)|(c<<(2*f))|(d<<(3*f));}
    function det(x){let a=x&(q-1),b=(x>>f)&(q-1),c=(x>>(2*f))&(q-1),d=x>>(3*f);return mul(a,d)^mul(b,c);}
    function unit(i,j,k){return i===j?0n:1n<<BigInt(idx[i][j]*n+k);}
    function wedge(a,b,k){let r=0n;for(let i=0;i<n;i++)if((a>>i)&1)for(let j=0;j<n;j++)if((b>>j)&1)r^=unit(i,j,k);return r;}
    function add(x){while(x){const p=x.toString(2).length-1;if(rows.has(p))x^=rows.get(p);else{rows.set(p,x);return true;}}return false;}
    let constraints=0;
    for(let a=0;a<=q;a++){
      const [r,s]=a===q?[0,1]:[1,a];
      const col=[],row=[];
      for(let i=0;i<f;i++){const t=1<<i,rt=mul(r,t),st=mul(s,t);col.push(enc(rt,0,st,0),enc(0,rt,0,st));row.push(enc(rt,st,0,0),enc(0,0,rt,st));}
      for(const basis of [col,row])for(let i=0;i<basis.length;i++)for(let j=i+1;j<basis.length;j++){
        if(det(basis[i])||det(basis[j])||det(basis[i]^basis[j]))throw Error("deficient subspace");
        for(let k=0;k<n;k++){add(wedge(basis[i],basis[j],k));constraints++;}
      }
    }
    const afterRankOne=N-rows.size;if(afterRankOne!==f*n)throw Error("determinant quotient");
    let fullPairs=0;
    if(f<=2){const deficient=[];for(let a=1;a<1<<n;a++)if(!det(a))deficient.push(a);
      for(const a of deficient)for(const b of deficient)if(!det(a^b)){for(let k=0;k<n;k++)if(add(wedge(a,b,k)))throw Error("missing rank-one pair");fullPairs++;}
    }
    let jacobi=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){add(unit(i,j,k)^unit(j,k,i)^unit(k,i,j));jacobi++;}
    if(rows.size!==N)throw Error("nonzero triple quotient");
    return {q,n,N,constraints,fullPairs,afterRankOne,jacobi,remaining:N-rows.size};
  }
  return [[1,3],[2,7],[3,11],[4,19]].map(([f,p])=>test(f,p));
}
console.log(JSON.stringify(check(), null, 2));
