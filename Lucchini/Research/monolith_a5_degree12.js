// Exact F2 computation for A5 acting on its 12 cosets of C5.
// Run: node Lucchini/Research/monolith_a5_degree12.js
"use strict";
const ok=(x,m)=>{if(!x)throw Error(m);};
const mul=(a,b)=>{let v=0;while(b){if(b&1)v^=a;b>>=1;a<<=1;if(a&4)a^=7;}return v;};
const prod=(a,b)=>[mul(a[0],b[0])^mul(a[1],b[2]),mul(a[0],b[1])^mul(a[1],b[3]),
  mul(a[2],b[0])^mul(a[3],b[2]),mul(a[2],b[1])^mul(a[3],b[3])];
const I=[1,0,0,1], x=[1,1,0,1], y=[0,2,3,1], key=a=>a.join("");
const group=[I], seen=new Set([key(I)]);
for(let i=0;i<group.length;i++)for(const g of [x,y]){
  const h=prod(g,group[i]);if(!seen.has(key(h))){seen.add(key(h));group.push(h);}
}
ok(group.length===60,"generators");
const z=prod(x,y), H=[I];
for(let h=z;key(h)!==key(I);h=prod(z,h)){ok(H.length<5,"order exceeded");H.push(h);}
ok(H.length===5,"not order 5");
const reps=[], coset=new Map();
for(const g of group)if(!coset.has(key(g))){
  for(const h of H)coset.set(key(prod(g,h)),reps.length);
  reps.push(g);
}
const d=reps.length;ok(d===12&&coset.size===60,"cosets");
const perm=[x,y].map(g=>reps.map(r=>coset.get(key(prod(g,r)))));
const apply=(p,v)=>p.reduce((w,j,i)=>w^((v>>i&1)<<j),0);
function add(B,v){
  for(let i=d-1;i>=0;i--)if(v>>i&1){
    if(B[i])v^=B[i];else{
      for(let j=i-1;j>=0;j--)if(v>>j&1)v^=B[j];
      for(let j=i+1;j<d;j++)if(B[j]>>i&1)B[j]^=v;
      B[i]=v;return true;
    }
  }return false;
}
const empty=()=>Array(d).fill(0);
const cyc=new Map();
for(let v=1;v<1<<d;v++){
  const a=empty(),q=[v];add(a,v);
  for(let i=0;i<q.length;i++)for(const p of perm){
    const w=apply(p,q[i]);if(add(a,w))q.push(w);
  }cyc.set(a.join(","),a);
}
const mods=[empty()], known=new Set([mods[0].join(",")]);
for(let i=0;i<mods.length;i++)for(const a of cyc.values()){
  const b=mods[i].slice();for(const v of a)add(b,v);
  const k=b.join(",");if(!known.has(k)){known.add(k);mods.push(b);}
}
const vact=(g,v)=>{
  const a=v&3,b=v>>2;
  return (mul(g[0],a)^mul(g[1],b)) | ((mul(g[2],a)^mul(g[3],b))<<2);
};
function homDim(a){
  const basis=a.filter(Boolean), k=basis.length, rows=[];
  for(const [g,p] of [[x,perm[0]],[y,perm[1]]])for(let j=0;j<k;j++){
    let w=apply(p,basis[j]);
    const c=basis.map(v=>w>>(31-Math.clz32(v))&1);
    ok(basis.reduce((s,v,i)=>s^(c[i]?v:0),0)===w,"not invariant");
    for(let l=0;l<4;l++){
      let row=0n;
      for(let i=0;i<k;i++)if(c[i])row^=1n<<BigInt(4*i+l);
      for(let i=0;i<4;i++)if(vact(g,1<<i)>>l&1)row^=1n<<BigInt(4*j+i);
      rows.push(row);
    }
  }
  const piv=new Map();
  for(let row of rows)while(row){
    const k=row.toString(2).length-1;
    if(piv.has(k))row^=piv.get(k);else{piv.set(k,row);break;}
  }return 4*k-piv.size;
}
const results=mods.map(a=>[a.filter(Boolean).length,homDim(a)]);
const histogram={};for(const [d,h] of results){const k=d+":"+h;histogram[k]=(histogram[k]||0)+1;}
console.log(JSON.stringify({group:group.length,degree:d,cyclic:cyc.size,submodules:mods.length,histogram},null,2));
ok(results.every(([d,h])=>h<4),"two natural quotients not excluded");

// An order-four coordinate lift: pairs are fibers over G/N_G(H).
const norm=group.filter(g=>H.some(h=>key(prod(g,z))===key(prod(h,g))));
ok(norm.length===10,"normalizer");
const blocks=[], blockId=new Map();
for(const r of reps)if(!blockId.has(coset.get(key(r)))){
  const points=[...new Set(norm.map(h=>coset.get(key(prod(r,h)))))];
  ok(points.length===2,"not pairs");
  for(const i of points)blockId.set(i,blocks.length);
  blocks.push(points);
}
ok(blocks.length===6&&blockId.size===12,"wrong partition");
for(const p of perm)for(const [i,j] of blocks)
  ok(blockId.get(p[i])===blockId.get(p[j]),"not equivariant");
const weights=blocks.map(([i,j])=>(1<<i)^(1<<j));
const L=empty();
for(const w of weights.slice(1))add(L,w^weights[0]);
ok(L.filter(Boolean).length===5&&homDim(L)===2,"wrong pair augmentation");
const plus=new Set(),minus=new Set();
for(let a=0;a<4**6;a++){
  let parity=0,vp=0,vn=0;
  for(let k=0;k<6;k++){
    const c=a>>(2*k)&3,[i,j]=blocks[k];
    parity^=c&1;
    vp|=(c<<(2*i))|(c<<(2*j));
    vn|=(c<<(2*i))|((-c&3)<<(2*j));
  }
  if(!parity){plus.add(vp);minus.add(vn);}
}
const inter=[...plus].filter(v=>minus.has(v));
ok(plus.size===2048&&minus.size===2048&&inter.length===64,"wrong group sizes");
ok(inter.every(v=>(v&0x555555)===0),"intersection doesn't vanish mod two");
console.log(JSON.stringify({normalizer:norm.length,blocks:blocks.length,
  pairAugmentationHom:homDim(L),plus:plus.size,minus:minus.size,intersection:inter.length,
  sumSize:plus.size*minus.size/inter.length}));
