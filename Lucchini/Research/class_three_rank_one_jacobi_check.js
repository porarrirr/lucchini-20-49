'use strict';
function check(f,poly){
 const q=1<<f,n=4*f;
 function mul(a,b){let c=0;while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&q)a^=poly}return c}
 const pack=(a,b,c,d)=>a|(b<<f)|(c<<(2*f))|(d<<(3*f));
 const unpack=x=>Array.from({length:4},(_,i)=>(x>>(i*f))&(q-1));
 const det=x=>{const [a,b,c,d]=unpack(x);return mul(a,d)^mul(b,c)};
 const pol=(a,b)=>det(a^b)^det(a)^det(b);
 const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
 function wedge(a,b){let v=0n;for(let k=0;k<pairs.length;k++){const [i,j]=pairs[k];if((((a>>i)&(b>>j))^((a>>j)&(b>>i)))&1)v|=1n<<BigInt(k)}return v}
 function rank(rows){const piv=new Map;for(let x of rows){while(x){let k=x.toString(2).length-1;if(piv.has(k))x^=piv.get(k);else{piv.set(k,x);break}}}return piv.size}
 const lines=Array.from({length:q},(_,t)=>[1,t]).concat([[0,1]]);
 let rows=[];
 for(const [u,v] of lines)for(let transpose=0;transpose<2;transpose++){
  const basis=[];
  for(let k=0;k<f;k++){const t=1<<k,a=mul(u,t),b=mul(v,t);
   basis.push(transpose?pack(a,b,0,0):pack(a,0,b,0));
   basis.push(transpose?pack(0,0,a,b):pack(0,a,0,b));
  }
  for(let i=0;i<basis.length;i++)for(let j=i+1;j<basis.length;j++){
    if(det(basis[i])||det(basis[j])||det(basis[i]^basis[j]))throw Error("rank-one condition");
    rows.push(wedge(basis[i],basis[j]))
  }
 }
 const r=rank(rows);
 if(pairs.length-r!==f)throw Error("wedge quotient dimension");
 function tensor(d,z){let t=0n;for(let i=0;i<f;i++)for(let j=0;j<n;j++)if(((d>>i)&(z>>j))&1)t^=1n<<BigInt(i*n+j);return t}
 let jac=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
   const a=1<<i,b=1<<j,c=1<<k;
   jac.push(tensor(pol(a,b),c)^tensor(pol(b,c),a)^tensor(pol(c,a),b));
 }
 const jr=rank(jac);
 if(jr!==f*n)throw Error("Jacobi quotient survives");
 return {q,n,wedgeDimension:pairs.length,rankOneRows:rows.length,rankOneRank:r,quotientDimension:pairs.length-r,jacobiRows:jac.length,jacobiRank:jr};
}
for (const [f,p] of [[1,3],[2,7],[3,11],[4,19]]) console.log(JSON.stringify(check(f,p)));
