/* Independent Agent 01 replay of the #93 portable dual; uses exact GF(2) bit operations. */
function verify(dualText,frameText,mode="all",report=()=>{},opts={}){
  const need=(b,msg)=>{if(!b)throw Error(msg)};
  const P32=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
  const ls=dualText.trim().split(/\r?\n/),[tag,ds,ns]=ls[0].split(/\s+/),d=+ds,n=+ns,W=6;
  need(tag==="crown-central-dual-v1"&&d===173&&n===30721&&ls.length===n+d+2,"dual format");
  function dec(s){let b=s.trim().split(/\s+/).reduce((x,y,i)=>x|(BigInt("0x"+y)<<BigInt(64*i)),0n);need(b>=0n&&b>>BigInt(d)===0n,"vector padding");return Uint32Array.from({length:W},(_,j)=>Number((b>>BigInt(j*32))&0xffffffffn))}
  const diag=dec(ls[1]),cross=ls.slice(2,2+d).map(dec),vbit=(v,i)=>(v[i>>>5]>>>(i&31))&1;
  for(let i=0;i<d;i++)for(let j=i;j<d;j++)need(!vbit(cross[i],j),"nontriangular form");
  const dot=(a,b,ao=0,bo=0)=>P32((a[ao]&b[bo])^(a[ao+1]&b[bo+1])^(a[ao+2]&b[bo+2])^(a[ao+3]&b[bo+3])^(a[ao+4]&b[bo+4])^(a[ao+5]&b[bo+5]));
  const zero=a=>!(a[0]|a[1]|a[2]|a[3]|a[4]|a[5]);
  const xor=(a,b)=>{for(let j=0;j<W;j++)a[j]^=b[j];return a};
  const same=(a,b)=>a.every((x,i)=>x===b[i]);
  function set(a,i){a[i>>>5]|=1<<(i&31)}
  function pack(a){let s="";for(let i=a.length-1;i>=0;i--)s+=a[i].toString(16).padStart(8,"0");return BigInt("0x"+(s||"0"))}
  const mc=[],pc=[];
  for(let i=0;i<d;i++){let m=new Uint32Array(W),p=new Uint32Array(W);for(let j=0;j<d;j++){let a=vbit(cross[j],i),b=vbit(cross[i],j);if(a^(i===j?vbit(diag,i):0))set(m,j);if(a^b)set(p,j)}mc.push(m);pc.push(p)}
  function lookup(cols){let t=new Uint32Array(24*256*W);for(let i=0;i<24;i++)for(let x=1;x<256;x++){let lo=x&-x,k=31-Math.clz32(lo),idx=i*8+k,off=(i*256+x)*W,prev=(i*256+(x^lo))*W;for(let j=0;j<W;j++)t[off+j]=t[prev+j]^(idx<d?cols[idx][j]:0)}return t}
  const mt=lookup(mc),pt=lookup(pc);
  function mask(v,t){let a=new Uint32Array(W);for(let i=0;i<24;i++){let x=(v[i>>>2]>>>((i&3)*8))&255;if(x){let o=(i*256+x)*W;for(let j=0;j<W;j++)a[j]^=t[o+j]}}return a}
  const V=new Uint32Array(n*W),M=new Uint32Array(n*W),Z=new Uint8Array(n),F=new Uint8Array(n),chosen=new Int32Array(d).fill(-1),cols=Array.from({length:d},()=>new Uint32Array(Math.ceil(n/32)));
  for(let i=0;i<n;i++){let [z,...words]=ls[i+d+2].trim().split(/\s+/);need(z==="0"||z==="1","scalar");let v=dec(words.join(" ")),m=mask(v,mt);V.set(v,i*W);M.set(m,i*W);Z[i]=+z;F[i]=dot(v,m);let cnt=0,pos=-1;for(let j=0;j<d;j++)if(vbit(v,j)){cnt++;pos=j;set(cols[j],i)}if(cnt===1&&chosen[pos]<0)chosen[pos]=i}
  need(chosen.every(i=>i>=0),"surjective parity");const col=cols.map(pack);
  const f=(a,b)=>{let z=(b&1?a:0)^(b&2?a<<1:0);return z^(z&4?7:0)},dec4=x=>[x&3,x>>2&3,x>>4&3,x>>6&3],enc=v=>v.reduce((a,x,i)=>a|(x<<(2*i)),0),det=x=>{let [a,b,c,d]=dec4(x);return f(a,d)^f(b,c)};
  const H=Array.from({length:256},(_,i)=>i).filter(x=>det(x)===1),hi=new Map(H.map((x,i)=>[x,i])),I=hi.get(65)*256,N=15360,E=46080;
  function mm(x,y){let [a,b,c,d]=dec4(x),[e,g,h,k]=dec4(y);return enc([f(a,e)^f(b,h),f(a,g)^f(b,k),f(c,e)^f(d,h),f(c,g)^f(d,k)])}
  const hm=H.map(a=>H.map(b=>hi.get(mm(a,b)))),act=H.map(x=>Array.from({length:256},(_,v)=>{let [a,b,c,d]=dec4(x),[e,g,h,k]=dec4(v);return enc([f(a,e)^f(b,g),f(c,e)^f(d,g),f(a,h)^f(b,k),f(c,h)^f(d,k)])}));
  function mul(x,y){return hm[x>>8][y>>8]*256+((x&255)^act[x>>8][y&255])}
  const gens=[I|65,hi.get(84)*256,hi.get(148)*256],Q=[I],idx=new Int32Array(N).fill(-1),R=new Int32Array(E),L=new Int32Array(E),tree=new Uint8Array(E),path=[[]];idx[I]=0;
  for(let i=0;i<Q.length;i++)for(let j=0;j<3;j++){let x=mul(Q[i],gens[j]);if(idx[x]<0){idx[x]=Q.length;Q.push(x);path.push([...path[i],j+1]);tree[3*i+j]=1}R[3*i+j]=idx[x];L[3*idx[x]+j]=i}
  need(Q.length===N,"crown order");
  const coord=new Int32Array(E).fill(-1),rev=[];for(let i=0;i<E;i++)if(!tree[i]){coord[i]=rev.length;rev.push(i)}need(rev.length===n,"Schreier rank");
  const invw=w=>w.slice().reverse().map(x=>-x);
  function word(w,start=0){let v=start,e=[];for(let a of w){need(Number.isInteger(a)&&a!==0&&Math.abs(a)<=3,"free letter");let j=Math.abs(a)-1;if(a<0)v=L[3*v+j];e.push((a<0?-1:1)*(3*v+j+1));if(a>0)v=R[3*v+j]}return [v,Int32Array.from(e)]}
  const template=rev.map(e=>{let w=[...path[Math.floor(e/3)],e%3+1,...invw(path[R[e]])];let [v,a]=word(w);need(v===0,"basis loop");return a});
  function translation(h){let t=new Int32Array(E);for(let i=0;i<N;i++){let v=idx[mul(h,Q[i])];for(let j=0;j<3;j++)t[3*i+j]=coord[3*v+j]}return t}
  function evalPath(a,t,v){v.fill(0);let z=0;for(let e of a){let k=t[Math.abs(e)-1];if(k<0)continue;let o=k*W;z^=Z[k]^dot(v,M,0,o)^(e<0?F[k]:0);for(let j=0;j<W;j++)v[j]^=V[o+j]}return z}
  const bad=q=>!(q>>8===I>>8&&det(q&255))&&mul(mul(q,q),mul(q,q))===I;
  let bad2=0,bad4=0,good=0;for(let q of Q){if(q===I)continue;if(mul(q,q)===I){if(bad(q))bad2++;else good++}else if(bad(q))bad4++}need(bad2===315&&bad4===3600&&good===180,"forbidden counts");
  const inverse=gens.map(g=>{let a=I;for(let j=0;j<8;j++){if(mul(g,a)===I)return a;a=mul(g,a)}throw Error("inverse")}),seen=new Set(),reps=[];
  for(let q of Q)if(q!==I&&bad(q)&&!seen.has(q)){reps.push(q);let queue=[q];seen.add(q);for(let x of queue)for(let j=0;j<3;j++){let y=mul(mul(gens[j],x),inverse[j]);need(bad(y),"bad conjugacy");if(!seen.has(y)){seen.add(y);queue.push(y)}}}need(reps.length===21&&seen.size===3915,"forbidden classes");
  const target=word([1,1,1,1])[1],root=translation(I),tmp=new Uint32Array(W);need(evalPath(target,root,tmp)===1&&zero(tmp),"target separator");
  // Packed BigInt row XOR, with a monotone leading-word scan.
  const frame=[],piv=new Array(n),rw=Math.ceil(n/32),rows=new Uint32Array(rw);let rank=0; const shard=mode==="shard";
  for(let l of frameText.trim().split(/\r?\n/)){let w=JSON.parse(l);need(Array.isArray(w)&&bad(Q[word(w)[0]]),"frame forbidden");let [end,a]=word([...w,...w,...w,...w]);need(end===0,"frame loop");frame.push(a);need(evalPath(a,root,tmp)===0&&zero(tmp),"root frame");if(shard)continue;rows.fill(0);let top=0;
    for(let e of a){let k=coord[Math.abs(e)-1];if(k>=0){rows[k>>>5]^=1<<(k&31);top=Math.max(top,k>>>5)}}
    let inserted=false,x=0n;for(let k=0;k<=top;k++)if(rows[k])x^=BigInt(rows[k])<<BigInt(k*32);let k=top;while(x){const w=Number(x>>BigInt(k*32));if(!w){--k;continue}const p=32*k+31-Math.clz32(w);if(piv[p]===undefined){piv[p]=x;rank++;inserted=true;break}x^=piv[p];}
    need(inserted,"dependent frame")
  }
  need(frame.length===n-d&&(shard||rank===frame.length),"frame rank");report({stage:shard?"frame-input-only":"frame",rank,bad2,bad4,good,classes:reps.length,target:1});if(mode==="frame")return {rank,bad2,bad4,good,classes:reps.length,target:1};
  let equiv=0;
  if(!shard)for(let g of gens){let t=translation(g),basis=Array.from(chosen,k=>{let v=new Uint32Array(W);evalPath(template[k],t,v);return v}),bt=lookup(basis);
    for(let i=0;i<n;i++){evalPath(template[i],t,tmp);need(same(tmp,mask(V.subarray(i*W,(i+1)*W),bt)),"parity equivariance "+i);equiv++}}
  report({stage:"equivariance",equiv});
  const sp=new Map(),orbit=[],tried=new Set();
  function signature(h){let t=translation(h),zvec=new Uint32Array(rw),bv=[],bz=[];
    for(let i=0;i<n;i++)if(evalPath(template[i],t,tmp))set(zvec,i);
    let offset=pack(zvec),forms=new Uint32Array(Math.ceil((d*(d+1)/2)/32));
    for(let k of chosen){let v=new Uint32Array(W);bz.push(evalPath(template[k],t,v));bv.push(v)}
    const bm=bv.map(v=>mask(v,mt));
    for(let i=0;i<d;i++){if(bz[i])offset^=col[i];if(dot(bv[i],bm[i]))set(forms,i);for(let j=0;j<i;j++){let uv=dot(bv[j],bm[i]),vu=dot(bv[i],bm[j]);if(uv)offset^=col[j]&col[i];if(uv^vu)set(forms,d+i*(i-1)/2+j)}}
    return offset|(pack(forms)<<BigInt(n));
  }
  function add(h){if(tried.has(h))return;tried.add(h);let v=signature(h);while(v){let s=v.toString(16),p=4*(s.length-1)+31-Math.clz32(parseInt(s[0],16)),r=sp.get(p);if(r===undefined){sp.set(p,v);orbit.push(h);return}v^=r}}
  if(shard){need(Array.isArray(opts.basis)&&opts.basis.length>0&&opts.basis[0]===I&&new Set(opts.basis).size===opts.basis.length&&opts.basis.every(h=>Number.isInteger(h)&&h>=0&&h<N),"shard orbit list");orbit.push(...opts.basis)}else{add(I);for(let h of orbit)for(let g of gens)add(mul(h,g));need(orbit.length>0,"empty orbit")}
  report({stage:shard?"orbit-input-only":"orbit",orbit:orbit.length,conjugations:tried.size,basis:orbit});
  if(mode==="orbit")return {rank,equiv,orbit:orbit.length,conjugations:tried.size,basis:orbit};
  const maps=orbit.map(translation);let frameChecks=0;
  const [f0,f1]=shard?(opts.frameRange||[0,0]):[0,maps.length];need(0<=f0&&f0<=f1&&f1<=maps.length,"frame shard range");for(let i=f0;i<f1;i++){let t=maps[i];for(let a of frame){need(evalPath(a,t,tmp)===0&&zero(tmp),"core frame "+i);frameChecks++}}
  report({stage:"core-frame",frameChecks,range:[f0,f1]});if(mode==="core-frame")return {rank,equiv,orbit:orbit.length,conjugations:tried.size,frameChecks};
  const chosenWords=Array.from(chosen,k=>{let e=rev[k];return [...path[Math.floor(e/3)],e%3+1,...invw(path[R[e]])]});
  let constants=0,norms=0,mixed=0;
  const [c0,c1]=shard?(opts.classRange||[0,0]):[0,reps.length];need(0<=c0&&c0<=c1&&c1<=reps.length,"class shard range");
  for(let q of reps.slice(c0,c1)){
    const w=path[idx[q]],four=word([...w,...w,...w,...w])[1],prefix=[[],w,[...w,...w],[...w,...w,...w]],loops=chosenWords.map(r=>prefix.map(p=>{let [v,a]=word([...p,...r,...invw(p)]);need(v===0,"norm loop");return a}));
    for(let h=0;h<maps.length;h++){
      let t=maps[h];need(evalPath(four,t,tmp)===0&&zero(tmp),"constant");constants++;
      const tail=[],polar=[];
      for(let i=0;i<d;i++){
        let v=new Uint32Array(W),z=0,seq=[],pol=[];
        for(let a of loops[i]){let u=new Uint32Array(W),s=evalPath(a,t,u);z^=s^dot(v,mask(u,mt));xor(v,u);seq.push(u);pol.push(mask(u,pt))}
        need(!z&&zero(v),"norm "+q+" "+h+" "+i);norms++;
        tail.push([xor(xor(seq[1].slice(),seq[2]),seq[3]),xor(seq[2].slice(),seq[3]),seq[3]]);polar.push(pol);
      }
      for(let a of tail)for(let b of polar){need((dot(a[0],b[0])^dot(a[1],b[1])^dot(a[2],b[2]))===0,"mixed "+q+" "+h);mixed++}
    }
    report({stage:"class",q,constants,norms,mixed});
  }
  need(frameChecks===(f1-f0)*frame.length&&constants===(c1-c0)*orbit.length&&norms===constants*d&&mixed===norms*d,"coverage");
  if(shard)return {status:"SHARD PASS (requires separately checked rank and orbit basis, and all shard ranges)",frameRange:[f0,f1],classRange:[c0,c1],frameChecks,constants,norms,mixed,basis:orbit};
  return {status:"COMPLETE SURVIVES",rank,equiv,orbit:orbit.length,conjugations:tried.size,frameChecks,constants,norms,mixed,bad2,bad4,good,classes:reps.length,target:1};
}
if (typeof module !== 'undefined' && require.main === module) {
  const fs = require('node:fs'), zlib = require('node:zlib');
  const read = p => (p.endsWith('.gz') ? zlib.gunzipSync(fs.readFileSync(p)) : fs.readFileSync(p)).toString('utf8');
  const [dual, frame, mode='all', options='{}'] = process.argv.slice(2);
  if (!dual || !frame) throw Error('usage: node agent01_crown_dual_bridge.js dual.gz frame.gz [frame|orbit|core-frame|all]');
  console.log(JSON.stringify(verify(read(dual),read(frame),mode,x=>console.log(JSON.stringify(x)),JSON.parse(options))));
}
