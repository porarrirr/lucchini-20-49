// Clean-room audit of the quotient marking and 48 relators in #149.
"use strict";
function buildQ() {
const ok=(x,m)=>{if(!x)throw Error(m);};
const M=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]];
const H=[[1,0,0,1]], id=H[0].join("");
for(let i=0;i<256;i++){
  const a=i>>6,b=i>>4&3,c=i>>2&3,d=i&3;
  if((M[a][d]^M[b][c])===1&&[a,b,c,d].join("")!==id)H.push([a,b,c,d]);
}
const code=new Map(H.map((h,i)=>[h.join(""),i]));
const prod=H.map(([a,b,c,d])=>H.map(([e,f,g,h])=>code.get(
  [M[a][e]^M[b][g],M[a][f]^M[b][h],M[c][e]^M[d][g],M[c][f]^M[d][h]].join(""))));
ok(H.length===60&&prod.every(r=>r.length===60&&!r.includes(undefined)),"SL2 table");
const W=H.map(([a,b,c,d])=>Array.from({length:256},(_,v)=>{
  const i=v&3,j=v>>2&3,k=v>>4&3,l=v>>6;
  return (M[a][i]^M[b][j])|((M[c][i]^M[d][j])<<2)|
    ((M[a][k]^M[b][l])<<4)|((M[c][k]^M[d][l])<<6);
}));
const mul=(x,y)=>(prod[x>>8][y>>8]<<8)|((x&255)^W[x>>8][y&255]);
const inv=x=>{const h=prod[x>>8].indexOf(0);return (h<<8)|W[h][x&255];};
const ord=x=>{let i=1,v=x;while(v){v=mul(v,x);ok(++i<=60,"element order");}return i;};
function close(seed,steps,advance){
  const list=[seed],seen=new Set(list);
  for(let i=0;i<list.length;i++)for(const g of steps){
    const v=advance(list[i],g);if(!seen.has(v)){list.push(v);seen.add(v);}
  }return list;
}
let gens;
outer: for(let a=1;a<60;a++)if(ord(a<<8)===3)for(let b=1;b<60;b++)if(ord(b<<8)===5&&
  close(0,[a,b],(x,y)=>prod[x][y]).length===60){gens=[a<<8,b<<8,65];break outer;}
ok(gens.join(",")==="512,768,65","pinned marking");
ok(close(0,gens,mul).length===15360,"marked quotient not generated");
const word=w=>w.reduce((x,i)=>mul(x,i>0?gens[i-1]:inv(gens[-i-1])),0);
const inverse=w=>w.slice().reverse().map(i=>-i),conj=(h,v)=>[...h,...v,...inverse(h)];
const bw=[[],[1],[2],[-2],[1,2],[1,-2],[2,2],[1,2,2]].map(h=>conj(h,[3]));
let sums=new Map([[0,[]]]);
bw.forEach((w,i)=>{const v=word(w);ok(v>0&&v<256,"basis not a translation");
  for(const [x,idx] of [...sums]){ok(!sums.has(x^v),"dependent basis");sums.set(x^v,[...idx,i]);}
});
ok(sums.size===256,"basis not spanning");
let rel=[[1,1,1],[2,2,2,2,2],[1,-2,1,-2],[3,3]];
for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)rel.push([...inverse(bw[i]),...inverse(bw[j]),...bw[i],...bw[j]]);
for(const g of [1,2])for(const wi of bw){
  const w=conj([g],wi);const idx=sums.get(word(w));ok(idx,"conjugate left translations");
  rel.push([...w,...inverse(idx.flatMap(i=>bw[i]))]);
}
ok(rel.length===48&&rel.every(w=>!word(w)),"presentation relators");
const good=x=>x<256&&(M[x&3][x>>6]^M[x>>2&3][x>>4&3])!==0;
const counts={},badClasses={},badElements={},bad=[];const seen=new Set();
for(let x=0;x<15360;x++){
  const o=ord(x);counts[o]=(counts[o]||0)+1;
  if((o!==2&&o!==4)||good(x)||seen.has(x))continue;
  const orbit=close(x,gens,(y,g)=>mul(mul(g,y),inv(g)));
  ok(orbit.every(y=>ord(y)===o&&!good(y)&&!seen.has(y)),"bad orbit overlap");
  for(const y of orbit)seen.add(y);
  bad.push(x);
  badClasses[o]=(badClasses[o]||0)+1;badElements[o]=(badElements[o]||0)+orbit.length;
}
ok(badClasses[2]===6&&badClasses[4]===15,"bad class counts");
ok(badElements[2]+badElements[4]+1===3916,"bad element count including identity");
ok(Object.keys(counts).join(",")==="1,2,3,4,5"&&counts[2]-badElements[2]===180,"order profile");
return {n:15360, gens, mul, inv, rel, bad, linearCodes:H.map(([a,b,c,d])=>a+4*b+16*c+64*d), summary:{gens,basis:bw.map(word),relators:rel.length,counts,badClasses,badElements}};
}
if (typeof module !== "undefined") {
  module.exports = {buildQ};
  if (require.main === module) console.log(JSON.stringify(buildQ().summary));
}
