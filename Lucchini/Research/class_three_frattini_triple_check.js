function check() {
  const n=4, pairs=[]; for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
  const vars=pairs.length*n, bit=i=>1n<<BigInt(i);
  function t(u,v,w){let z=0n;for(let p=0;p<pairs.length;p++){const [i,j]=pairs[p];if((((u>>i)&1)*((v>>j)&1))^(((u>>j)&1)*((v>>i)&1)))for(let k=0;k<n;k++)if((w>>k)&1)z^=bit(p*n+k);}return z;}
  const det=u=>((u&1)*((u>>3)&1))^(((u>>1)&1)*((u>>2)&1));
  const B=(u,v)=>det(u^v)^det(u)^det(v);
  const rows=[], labels=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){const a=1<<i,b=1<<j,c=1<<k;rows.push(t(a,b,c)^t(b,c,a)^t(c,a,b));labels.push(`Jacobi(${a},${b},${c})`);}
  for(let u=1;u<16;u++)if(!det(u))for(let j=0;j<n;j++){const v=1<<j;rows.push(t(u,v,u)^(B(u,v)?bit(vars):0n));labels.push(`short(${u},${v})`);}
  const basis=new Map();let cert=0n;
  for(let i=0;i<rows.length;i++){let x=rows[i],p=bit(i);while(x){let k=x.toString(2).length-1;if(k===vars&&x===bit(vars)){cert=p;break;} // do not pivot on RHS, use coefficients
    let y=x&(bit(vars)-1n);if(!y){cert=p;break;}k=y.toString(2).length-1;const old=basis.get(k);if(old){x^=old[0];p^=old[1];}else{basis.set(k,[x,p]);break;}}
    if(cert)break;
  }
  if(!cert)throw Error("no contradiction");
  let xor=0n;const selected=[];for(let i=0;i<rows.length;i++)if(cert&bit(i)){xor^=rows[i];selected.push(labels[i]);}
  if(xor!==bit(vars))throw Error("bad certificate");
  // independent brute force over the 4x4 determinants and verifying rank-one count
  if(Array.from({length:15},(_,i)=>i+1).filter(x=>!det(x)).length!==9)throw Error("rank one count");
  return {variables:vars,equations:rows.length,certificate:selected,xor:xor.toString(16),rankBeforeContradiction:basis.size};
}
console.log(JSON.stringify(check(),null,2));
