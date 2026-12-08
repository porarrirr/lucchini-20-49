'use strict';
function tripleKernelCheck(){
 const results=[];
 for(const [f,mod] of [[1,3],[2,7],[3,11]]){
  const q=1<<f,n=4*f,mask=q-1;
  function mul(a,b){let v=0;while(b){if(b&1)v^=a;b>>=1;a<<=1;if(a&q)a^=mod}return v}
  const coord=(w,i)=>(w>>(f*i))&mask;
  const det=w=>mul(coord(w,0),coord(w,3))^mul(coord(w,1),coord(w,2));
  const pair=Array.from({length:n},()=>Array(n).fill(-1));let k=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pair[i][j]=pair[j][i]=k++;
  const count=k*n+f;
  const bit=i=>1n<<BigInt(i);
  const t=(i,j,l)=>i===j?0n:bit(pair[i][j]*n+l);
  const rows=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let l=j+1;l<n;l++)rows.push(t(i,j,l)^t(j,l,i)^t(l,i,j));
  const jacobi=rows.length;
  let deficient=0;
  for(let w=1;w<(1<<n);w++)if(det(w)===0){
   deficient++;
   const idx=[];for(let i=0;i<n;i++)if(w&(1<<i))idx.push(i);
   for(let j=0;j<n;j++){
    let r=0n;for(const i of idx)for(const l of idx)r^=t(i,j,l);
    const d=det(w^(1<<j))^det(w)^det(1<<j);
    for(let i=0;i<f;i++)if(d&(1<<i))r^=bit(k*n+i);
    rows.push(r);
   }
  }
  function eliminate(rs){const basis=Array(count).fill(0n);let rank=0;
   for(let r of rs){while(r){const p=r.toString(2).length-1;if(basis[p])r^=basis[p];else{basis[p]=r;rank++;break}}}return rank}
  const rank=eliminate(rows),rankWithoutJacobi=eliminate(rows.slice(jacobi));
  if(deficient!==(q*q-1)**2/(q-1)||rank!==count)throw Error("unexpected rank "+f+" "+rank);
  results.push({q,n,deficient,jacobi,rows:rows.length,variables:count,rank,rankWithoutJacobi});
 }
 return results;
}
console.log(JSON.stringify(tripleKernelCheck(), null, 2));
