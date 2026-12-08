// Exact Z/4 norm membership in determinant covers, including Schur twists.
// Run: node Lucchini/Research/twisted_determinant_norm.js [1|2] [0|1]
// Adapted from #79's two-bit triangular basis, with independent replay.
function run(cb,tw) {
  const p=256<<cb;
  function fm(a,b){let c=(b&1?a:0)^(b&2?a<<1:0);return c&4?c^7:c}
  const det=(u,v)=>fm(u&3,v>>2)^fm(u>>2,v&3);
  const f=a=>cb===1?a^fm(a,a):a;
  const H=[];
  for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++)
    if((fm(a,d)^fm(b,c))===1)H.push([a,b,c,d]);
  function act([a,b,c,d],w){let r=w&~255;for(let j of [0,4]){
    let u=(w>>j)&3,v=(w>>(j+2))&3;
    r|=(fm(a,u)^fm(b,v))<<j;r|=(fm(c,u)^fm(d,v))<<(j+2)}return r}
  const h=[1,1,0,1],ha=Array.from({length:p},(_,w)=>act(h,w));
  function mul(g,k){
    let a=g&(p-1),b=k&(p-1),i=g/p|0,j=k/p|0,v=i?ha[b]:b,w=a&255;
    return (w^(v&255))|(((a>>8)^(v>>8)^f(det(w&15,(v>>4)&15))^(i&&j?tw:0))<<8)|((i^j)*p)
  }
  const bits=Array.from({length:2*p},(_,i)=>1n<<BigInt(i));
  const bit=i=>bits[i]??(1n<<BigInt(i));
  function top(x){let s=x.toString(16);return 4*(s.length-1)+Math.floor(Math.log2(parseInt(s[0],16)))}
  const add=([a,b],[c,d])=>[a^c,b^d^(a&c)];
  const neg=([a,b])=>[a,b^a];
  const twice=([a,b])=>[0n,a];
  const nz=([a,b])=>!!(a||b);
  const eq=([a,b],[c,d])=>a===c&&b===d;
  const assert=(x,msg)=>{if(!x)throw Error(msg)};
  function* entries([a,b]){let v=a|b;while(v){let j=top(v),t=bit(j);v^=t;yield [j,Number(!!(a&t))+2*Number(!!(b&t))]}}
  class Basis {
    constructor(){this.b=[]}
    insert(u,pr=[0n,0n]) {
      let changed=false;
      while(nz(u)){
        let [a,b]=u,j=top(a|b),t=bit(j),entry=this.b[j];
        if(!entry){
          if(a&t){if(b&t){u=neg(u);pr=neg(pr)}this.b[j]=[u,pr];return true}
          this.b[j]=[u,pr];changed=true;u=twice(u);pr=twice(pr);continue
        }
        let [v,s]=entry,[c,d]=v;
        if(c&t){
          if(a&t){if(!(b&t)){v=neg(v);s=neg(s)}}else{v=twice(v);s=twice(s)}
          u=add(u,v);pr=add(pr,s)
        }else if(!(a&t)){u=add(u,v);pr=add(pr,s)}
        else{
          if(b&t){u=neg(u);pr=neg(pr)}
          this.b[j]=[u,pr];changed=true;u=add(v,twice(u));pr=add(s,twice(pr))
        }
      }return changed
    }
    representation(u){
      let pr=[0n,0n];
      while(nz(u)){
        let [a,b]=u,j=top(a|b),t=bit(j),entry=this.b[j];
        if(!entry)return null;
        let[v,s]=entry,[c,d]=v;
        if(c&t){
          if(a&t){if(!(b&t)){v=neg(v);s=neg(s)}}else{v=twice(v);s=twice(s)}
        }else if(a&t)return null;
        u=add(u,v);pr=add(pr,s)
      }return neg(pr)
    }
  }
  function orbit(b,x){
    let z=[],cur=x;for(let j=0;j<4;j++){z.push(cur);cur=mul(b,cur)}
    assert(cur===x&&new Set(z).size===4&&b>=p,"invalid BAD orbit");return z
  }
  function row(b,x){let r=0n;for(let z of orbit(b,x))r|=bit(z);return [r,0n]}
  const B=new Basis(),src=[];let num=0,rows=0;
  for(let b=p;b<2*p;b++){
    let bb=mul(b,b);if(!bb||b>mul(bb,b))continue;
    assert(mul(bb,bb)===0,"order");num++;
    for(let x=0;x<p;x++){let z=mul(bb,x);if(x<z){
      let r=row(b,x);if(B.insert(r))src.push([b,x]);rows++
    }}
  }
  // Rebuild the local basis with provenance in the selected original rows.
  const T=new Basis();src.forEach(([b,x],i)=>T.insert(row(b,x),[bit(i),0n]));
  assert(T.b.length===B.b.length,"basis length");
  for(let j=0;j<B.b.length;j++)assert((!B.b[j]&&!T.b[j])||(B.b[j]&&T.b[j]&&eq(B.b[j][0],T.b[j][0])),"basis mismatch");
  const L=T.b.slice(0,p).filter(Boolean);
  // Independent scalar replay of every local intersection row, including
  // cancellation of all outside-P coordinates.
  const localArrays=[];
  for(let [r,pr] of L){
    let a=new Uint8Array(2*p);
    for(let [i,k] of entries(pr))for(let z of orbit(...src[i]))a[z]=(a[z]+k)%4;
    let expected=new Uint8Array(2*p);for(let [i,k] of entries(r))expected[i]=k;
    assert(a.every((v,i)=>v===expected[i]),"local direct replay");
    assert(a.slice(p).every(v=>v===0),"outside-P cancellation");
    localArrays.push(a.slice(0,p))
  }
  function trans(v,h){let r=0n;while(v){let j=top(v);v^=bit(j);r^=bit(act(h,j))}return r}
  const C=new Basis(),src2=[];
  const targets=Array.from({length:(1<<cb)-1},(_,i)=>[1n^bit(256*(i+1)),bit(256*(i+1))]);
  let count=0;
  for(let h of H){count++;for(let i=0;i<L.length;i++){
    let [a,b]=L[i][0],r=[trans(a,h),trans(b,h)];
    if(C.insert(r,[bit(src2.length),0n]))src2.push([h,i])
  }if(targets.every(t=>C.representation(t)!==null))break}
  const certLengths=[];
  for(let c=1;c<1<<cb;c++){
    let pr=C.representation(targets[c-1]);assert(pr!==null,"target survives");
    let out=new Uint8Array(p),n=0;
    for(let [j,k] of entries(pr)){
      n++;let [h,i]=src2[j],a=localArrays[i];
      for(let v=0;v<p;v++)if(a[v]){let z=act(h,v);out[z]=(out[z]+k*a[v])%4}
    }
    assert(out.every((v,i)=>v===(i===0?1:i===256*c?3:0)),"global direct replay");
    certLengths.push(n)
  }
  return {cb,tw,num,rows,local:B.b.filter(Boolean).length,localP:L.length,global:C.b.filter(Boolean).length,conjugates:count,certLengths,verified:true}
}
if(typeof process!=="undefined"&&process.argv[2])console.log(JSON.stringify(run(Number(process.argv[2]),Number(process.argv[3]??1))));
else for(let cb of [1,2])for(let tw of [0,1])console.log(JSON.stringify(run(cb,tw)));
