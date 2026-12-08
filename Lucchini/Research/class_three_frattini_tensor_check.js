"use strict";
// Exact GF(2) tensor elimination. This is not a group-extension enumeration.
function run(f, poly) {
  const q=1<<f, n=4*f, mask=q-1, W=1<<n;
  function mul(a,b) {let c=0;while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&q)a^=poly;}return c;}
  function det(w) {return mul(w&mask,(w>>(3*f))&mask)^mul((w>>f)&mask,(w>>(2*f))&mask);}
  function polar(a,b){return det(a^b)^det(a)^det(b);}
  const basis=Array.from({length:n},(_,i)=>1<<i);
  const idx=Array.from({length:n},()=>Array(n).fill(-1));
  let d=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){idx[i][j]=idx[j][i]=d;d+=n;}
  const T=(i,j,k)=>i===j?0n:1n<<BigInt(idx[i][j]+k);
  const L=v=>BigInt(v)<<BigInt(d);
  const piv=Array(d+f).fill(0n);
  // Use lowest pivot, so lambda-only rows remain at the end.
  function add(r){while(r){const p=(r&-r).toString(2).length-1;if(piv[p])r^=piv[p];else{piv[p]=r;return;}}}
  function reduce(r){while(r){const p=(r&-r).toString(2).length-1;if(!piv[p])return r;r^=piv[p];}return 0n;}
  let jac=0, short=0, roots=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){add(T(i,j,k)^T(j,k,i)^T(k,i,j));jac++;}
  for(let w=1;w<W;w++)if(det(w)===0){roots++;const bits=basis.map((b,i)=>w&b?i:-1).filter(i=>i>=0);
    for(let i=0;i<n;i++){let r=L(polar(basis[i],w));for(const j of bits)for(const k of bits)r^=T(i,j,k);add(r);short++;}
  }
  if(roots!==(q-1)*(q+1)**2)throw Error("rank-one count");
  for(let i=0;i<f;i++)if(reduce(L(1<<i))!==0n)throw Error("nonzero determinant coefficient survives");
  // Obstruction to dropping the descent hypothesis: E=W plus one scalar.
  // T(a,b,c)=ell(a)B(b,c)+ell(b)B(a,c); B is coefficient 0 of polar.
  const B=(a,b)=>polar(a&(W-1),b&(W-1))&1;
  const ell=a=>a>=W?1:0;
  const TT=(a,b,c)=>(ell(a)&B(b,c))^(ell(b)&B(a,c));
  const eb=basis.concat(W);
  let controls=0;
  for(const a of eb)for(const b of eb)for(const c of eb){if(TT(a,b,c)!==TT(b,a,c)||TT(a,a,c)!==0||(TT(a,b,c)^TT(b,c,a)^TT(c,a,b)))throw Error("control Jacobi");controls++;}
  for(let w=1;w<W;w++)if(det(w)===0)for(const v of eb){if(TT(v,w^W,w^W)!==B(v,w))throw Error("control short lifts");controls++;}
  if(!B(1,1<<(3*f)))throw Error("control determinant not nonzero");
  return {f,n,tensorVariables:d,determinantVariables:f,jacobiRows:jac,rankOne:roots,shortRows:short,rank:piv.filter(Boolean).length,forcedZero:f,controls};
}
function regression(){return [[1,3],[2,7],[3,11]].map(([f,p])=>run(f,p));}
console.log(JSON.stringify(regression(),null,2));
