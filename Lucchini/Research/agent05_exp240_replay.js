'use strict';
// Independent replay of pinned #93 portable data; no elimination of the crown membership matrix.
function replay240(dual, frame, mode="full") {
  const assert=(v,msg)=>{if(!v)throw new Error(msg)};
  const par=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
  const d=173,n=30721,K=6,N=Math.ceil(n/32);
  const dot=(a,i,b,j)=>par((a[i]&b[j])^(a[i+1]&b[j+1])^(a[i+2]&b[j+2])^(a[i+3]&b[j+3])^(a[i+4]&b[j+4])^(a[i+5]&b[j+5]));
  const bit=(a,i,b)=>(a[i+(b>>>5)]>>>(b&31))&1;
  const big=a=>BigInt("0x"+Array.from(a).reverse().map(v=>(v>>>0).toString(16).padStart(8,"0")).join(""));
  const parseVec=s=>{let w=s.trim().split(/\s+/);assert(w.length===3,"vector size");let r=new Uint32Array(K);for(let i=0;i<3;i++){let v=BigInt("0x"+w[i]);assert(v>=0n&&v<1n<<64n,"word overflow");r[2*i]=Number(v&0xffffffffn);r[2*i+1]=Number(v>>32n)}assert((r[5]>>>13)===0,"vector overflow");return r};
  const lines=dual.trimEnd().split("\n");assert(lines.length===n+d+2&&lines[0]==="crown-central-dual-v1 173 30721","header");
  const sq=parseVec(lines[1]),cross=new Uint32Array(d*K),polar=new Uint32Array(d*K);
  for(let i=0;i<d;i++){let r=parseVec(lines[2+i]);for(let j=i;j<d;j++)assert(!bit(r,0,j),"triangular form");cross.set(r,i*K);for(let j=0;j<i;j++)if(bit(r,0,j)){polar[i*K+(j>>>5)]^=1<<(j&31);polar[j*K+(i>>>5)]^=1<<(i&31)}}
  function mask(v,off=0,rows=cross,diagonal=true){let r=new Uint32Array(K);if(diagonal)for(let k=0;k<K;k++)r[k]=sq[k]&v[off+k];for(let i=0;i<d;i++)if(dot(rows,i*K,v,off))r[i>>>5]^=1<<(i&31);return r}
  const V=new Uint32Array(n*K),M=new Uint32Array(n*K),Z=new Uint8Array(n),Flip=new Uint8Array(n);
  let chosen=new Int32Array(d).fill(-1);
  const col32=Array.from({length:d},()=>new Uint32Array(N));
  for(let i=0;i<n;i++){const s=lines[d+2+i].trim().split(/\s+/);assert(s.length===4&&/^[01]$/.test(s[0]),"image");const v=parseVec(s.slice(1).join(" "));V.set(v,i*K);Z[i]=+s[0];const m=mask(v);M.set(m,i*K);Flip[i]=dot(v,0,m,0);let count=0,idx=-1;for(let j=0;j<d;j++)if(bit(v,0,j)){col32[j][i>>>5]|=1<<(i&31);idx=j;count++}if(count===1&&chosen[idx]<0)chosen[idx]=i}
  assert(chosen.every(i=>i>=0),"retained basis");const cols=col32.map(big);
  const gf=(a,b)=>{const z=((b&1)?a:0)^((b&2)?a<<1:0);return z^((z&4)?7:0)};
  const dec=a=>[a&3,(a>>2)&3,(a>>4)&3,(a>>6)&3],enc=a=>a.reduce((z,x,i)=>z|(x<<(2*i)),0);
  const det=a=>{let [x,y,z,t]=dec(a);return gf(x,t)^gf(y,z)};
  const mm=(a,b)=>[gf(a[0],b[0])^gf(a[1],b[2]),gf(a[0],b[1])^gf(a[1],b[3]),gf(a[2],b[0])^gf(a[3],b[2]),gf(a[2],b[1])^gf(a[3],b[3])];
  const H=Array.from({length:256},(_,i)=>i).filter(i=>det(i)===1),hi=new Int16Array(256).fill(-1);H.forEach((a,i)=>hi[a]=i);assert(H.length===60,"SL2");
  const hm=H.map(a=>H.map(b=>hi[enc(mm(dec(a),dec(b)))])),act=H.map(a=>Array.from({length:256},(_,b)=>{const [x,y,z,t]=dec(b),u=dec(a);return enc([gf(u[0],x)^gf(u[1],y),gf(u[2],x)^gf(u[3],y),gf(u[0],z)^gf(u[1],t),gf(u[2],z)^gf(u[3],t)])}));
  const mul=(a,b)=>(hm[a>>>8][b>>>8]<<8)|((a&255)^act[a>>>8][b&255]);
  const e=hi[65]<<8,gens=[e|65,hi[84]<<8,hi[148]<<8],Q=[e],idx=new Int32Array(15360).fill(-1);idx[e]=0;
  const words=[[]],parent=[-1],pedge=[-1],tree=new Uint8Array(46080),right=new Int32Array(46080),left=new Int32Array(46080);
  for(let i=0;i<Q.length;i++)for(let j=0;j<3;j++){const x=mul(Q[i],gens[j]);if(idx[x]<0){idx[x]=Q.length;Q.push(x);words.push([...words[i],j+1]);parent.push(i);pedge.push(3*i+j);tree[3*i+j]=1}const k=idx[x];right[3*i+j]=k;left[3*k+j]=i}
  assert(Q.length===15360,"crown size");
  const inv=w=>w.slice().reverse().map(x=>-x),repeat=(w,k)=>Array.from({length:k},()=>w).flat();
  const chord=new Int32Array(46080).fill(-1),edges=[];
  for(let i=0;i<46080;i++)if(!tree[i]){chord[i]=edges.length;edges.push(i)}
  assert(edges.length===n,"Schreier rank");
  const basisWords=Array.from(chosen,i=>{let k=edges[i],v=Math.floor(k/3);return [...words[v],k%3+1,...inv(words[right[k]])]});
  function trace(start,w,emit){let v=start;for(let a of w){assert(Number.isInteger(a)&&a!==0&&Math.abs(a)<=3,"free letter");let j=Math.abs(a)-1;if(a>0){let k=3*v+j;emit(k,1);v=right[k]}else{v=left[3*v+j];emit(3*v+j,-1)}}return v}
  const endpoint=(start,w)=>trace(start,w,()=>{});
  function chordWord(w){let out=[];assert(trace(0,w,(k,s)=>{if(chord[k]>=0)out.push(s*(chord[k]+1))})===0,"not a relation");return out}
  const bad=q=>{if(q===e)return true;if((q>>>8)===(e>>>8)&&det(q&255)!==0)return false;let y=mul(q,q);return mul(y,y)===e};
  let inverses=Q.map((q,i)=>Q[endpoint(0,inv(words[i]))]),seen=new Set(),reps=[],badCount=0,goodCount=0;
  for(let i=0;i<Q.length;i++){const q=Q[i];if((q>>>8)===(e>>>8)&&det(q&255))goodCount++;if(!bad(q))continue;badCount++;if(seen.has(q))continue;for(let j=0;j<Q.length;j++)seen.add(mul(mul(Q[j],q),inverses[j]));if(q!==e)reps.push(i)}
  assert(badCount===3916&&goodCount===180&&reps.length===21,"forbidden profile");
  function evalRaw(w,A){let v=new Uint32Array(K),z=0;for(let a of w){let i=Math.abs(a)-1,o=i*K;z^=A.z[i]^dot(v,0,A.m,o)^(a<0?A.f[i]:0);for(let k=0;k<K;k++)v[k]^=A.v[o+k]}return [v,z]}
  const orig={v:V,m:M,z:Z,f:Flip},zero=v=>v.every(x=>x===0);
  const t=chordWord([1,1,1,1]),t4=evalRaw(t,orig);assert(zero(t4[0])&&t4[1]===1,"target separation");
  const omega4=(a,b)=>{let s=0;for(let i=0;i<d;i++)if(a[i]){if(bit(sq,0,i))s+=a[i]*b[i];for(let j=0;j<i;j++)if(bit(cross,i*K,j))s+=a[i]*b[j]}return s&3};
  function liftWord(w){let v=new Uint8Array(d),z=0;for(let a of w){let i=Math.abs(a)-1,o=i*K,u=Uint8Array.from({length:d},(_,j)=>bit(V,o,j));let s=Z[i];if(a<0){s=(-s+omega4(u,u))&3;u=u.map(x=>(-x)&3)}z=(z+s+omega4(v,u))&3;for(let j=0;j<d;j++)v[j]=(v[j]+u[j])&3}return [v,z]}
  const t8=liftWord(chordWord(Array(8).fill(1)));assert(zero(t8[0])&&t8[1]===2,"literal mod4 witness");
  const fs=frame.trimEnd().split("\n").map(JSON.parse);assert(fs.length===n-d,"frame count");
  const frameChords=[],piv=Array(n);let rank=0;
  const doRank=mode==="full"||mode==="partial"||mode==="rank";
  function top(x,upper){let shift=Math.max(0,upper-31);let z=Number(x>>BigInt(shift));if(z)return shift+31-Math.clz32(z);
    const h=x.toString(16);return (h.length-1)*4+31-Math.clz32(parseInt(h[0],16))}

  const result0={crown:Q.length,rank:n,forbidden:badCount,good:goodCount,classes:reps.length+1,parity:d,targetFourth:t4[1],targetEighth:t8[1]};
  if(mode==="witness")return result0;
  for(let i=0;i<fs.length;i++){let w=fs[i];assert(Array.isArray(w)&&bad(Q[endpoint(0,w)]),"not forbidden frame "+i);let r=chordWord(repeat(w,4));frameChords.push(r);let [p,z]=evalRaw(r,orig);assert(zero(p)&&z===0,"root frame "+i);
    if(!doRank)continue;
    let row=0n;for(let a of r)row^=1n<<BigInt(Math.abs(a)-1);
    let k=n-1;for(;;){assert(row!==0n,"dependent frame "+i);k=top(row,k);if(!piv[k]){piv[k]=row;rank++;break}row^=piv[k]}
  }
  if(mode==="root")return {...result0,rootFrameChecks:frameChords.length};
  if(doRank)assert(rank===n-d,"frame rank");
  if(mode==="rank")return {...result0,frameRank:rank,rootFrameChecks:frameChords.length};
  const directSamples=32;for(let i=0;i<directSamples;i++){let r=frameChords[Math.floor(i*frameChords.length/directSamples)],a=liftWord([...r,...r]);assert(zero(a[0])&&a[1]===0,"literal mod4 forbidden sample")}
  const result={crown:Q.length,rank:n,forbidden:badCount,good:goodCount,classes:reps.length+1,frameRank:doRank?rank:null,parity:d,rootFrameChecks:frameChords.length,targetFourth:t4[1],targetEighth:t8[1],literalForbiddenEighthChecks:directSamples};
  if(mode==="partial")return result;
  const EV=new Uint32Array(46080*K),EM=new Uint32Array(46080*K),EZ=new Uint8Array(46080),EF=new Uint8Array(46080);
  for(let i=0;i<n;i++){let k=edges[i];EV.set(V.subarray(i*K,(i+1)*K),k*K);EM.set(M.subarray(i*K,(i+1)*K),k*K);EZ[k]=Z[i];EF[k]=Flip[i]}
  function makeMap(h){const T=Int32Array.from(Q,q=>idx[mul(h,q)]),pv=new Uint32Array(Q.length*K),pm=new Uint32Array(Q.length*K),pz=new Uint8Array(Q.length);
    for(let i=1;i<Q.length;i++){let u=parent[i],k=3*T[u]+pedge[i]%3,o=K*i,oo=K*u,ek=K*k;pz[i]=pz[u]^EZ[k]^dot(pv,oo,EM,ek);for(let l=0;l<K;l++){pv[o+l]=pv[oo+l]^EV[ek+l];pm[o+l]=pm[oo+l]^EM[ek+l]}}
    let v=new Uint32Array(n*K),m=new Uint32Array(n*K),z=new Uint8Array(n),f=new Uint8Array(n),tmp=new Uint32Array(K);
    for(let i=0;i<n;i++){let k=edges[i],u=Math.floor(k/3),w=right[k],l=3*T[u]+k%3,o=K*i,uo=K*u,wo=K*w,lo=K*l;for(let a=0;a<K;a++){tmp[a]=pv[uo+a]^EV[lo+a];v[o+a]=tmp[a]^pv[wo+a];m[o+a]=pm[uo+a]^EM[lo+a]^pm[wo+a]}z[i]=pz[u]^EZ[l]^dot(pv,uo,EM,lo)^pz[w]^dot(pv,wo,pm,wo)^dot(tmp,0,pm,wo);f[i]=dot(v,o,m,o)}
    return {v,m,z,f}}
  const root=makeMap(e);for(let i=0;i<n;i++){assert(root.z[i]===Z[i],"root scalar");for(let k=0;k<K;k++)assert(root.v[i*K+k]===V[i*K+k],"root parity")}
  function actionCheck(A){const actual=Array.from({length:d},()=>new Uint32Array(N));for(let i=0;i<n;i++)for(let j=0;j<d;j++)if(bit(A.v,i*K,j))actual[j][i>>>5]|=1<<(i&31);for(let j=0;j<d;j++){let expected=0n;for(let i=0;i<d;i++)if(bit(A.v,chosen[i]*K,j))expected^=cols[i];assert(expected===big(actual[j]),"parity action")}}
  for(let h of gens)actionCheck(makeMap(h));result.actionChecks=3*n;
  function signature(A){let oz=new Uint32Array(N);for(let i=0;i<n;i++)if(A.z[i])oz[i>>>5]|=1<<(i&31);let off=big(oz),q=new Uint32Array(Math.ceil((d+d*(d-1)/2)/32));
    const set=k=>q[k>>>5]|=1<<(k&31);
    for(let i=0;i<d;i++){let u=chosen[i],uo=K*u;if(A.z[u])off^=cols[i];if(A.f[u])set(i);for(let j=0;j<i;j++){let vo=K*chosen[j],a=dot(A.v,vo,A.m,uo),b=dot(A.v,uo,A.m,vo);if(a)off^=cols[i]&cols[j];if(a^b)set(d+i*(i-1)/2+j)}}
    return off|(big(q)<<BigInt(n))}
  function evPath(start,w){let v=new Uint32Array(K),m=new Uint32Array(K),z=0;assert(trace(start,w,(k,s)=>{let o=K*k;z^=EZ[k]^dot(v,0,EM,o)^(s<0?EF[k]:0);for(let a=0;a<K;a++){v[a]^=EV[o+a];m[a]^=EM[o+a]}})===start,"not closed path");return {v,m,z}}
  let normCount=0,mixCount=0,frameCount=0,constants=0;
  function verifyMap(h,A){const start=idx[h];for(let i=0;i<frameChords.length;i++){const [v,z]=evalRaw(frameChords[i],A);assert(zero(v)&&z===0,"frame failure "+h+":"+i);frameCount++}
    for(let ri of reps){let w=words[ri],c=evPath(start,repeat(w,4));assert(zero(c.v)&&c.z===0,"constant "+h+":"+ri);constants++;
      const suffixes=new Uint32Array(d*3*K),pmasks=new Uint32Array(d*3*K),pre=Array.from({length:4},(_,i)=>repeat(w,i)),post=pre.map(inv);
      for(let i=0;i<d;i++){let vv=new Uint32Array(K),z=0,seq=[];for(let k=0;k<4;k++){let a=evPath(start,[...pre[k],...basisWords[i],...post[k]]);z^=a.z^dot(vv,0,a.m,0);for(let j=0;j<K;j++)vv[j]^=a.v[j];seq.push(a.v);if(k<3)pmasks.set(mask(a.v,0,polar,false),(3*i+k)*K)}assert(zero(vv)&&z===0,"single "+h+":"+ri+":"+i);normCount++;let su=new Uint32Array(K);for(let k=3;k>0;k--){for(let j=0;j<K;j++)su[j]^=seq[k][j];suffixes.set(su,(3*i+k-1)*K)}}
      for(let i=0;i<d;i++)for(let j=0;j<d;j++){let a=3*i*K,b=3*j*K;if(dot(suffixes,a,pmasks,b)^dot(suffixes,a+K,pmasks,b+K)^dot(suffixes,a+2*K,pmasks,b+2*K))throw Error("mixed "+h+":"+ri+":"+i+":"+j);mixCount++}
    }
  }
  const sigPiv=new Map(),queue=[],tested=new Set();
  function add(h){if(tested.has(h))return;tested.add(h);let A=makeMap(h),s=signature(A);while(s){let hex=s.toString(16),k=(hex.length-1)*4+31-Math.clz32(parseInt(hex[0],16));if(sigPiv.has(k))s^=sigPiv.get(k);else{sigPiv.set(k,s);queue.push(h);if(mode!=="orbit")verifyMap(h,A);return}}}
  if(mode.startsWith("maps:")){const hs=mode.slice(5).split(",").map(Number);for(const h of hs){assert(Number.isInteger(h)&&h>=0&&h<15360,"map h");verifyMap(h,makeMap(h))}return {...result,checkedMaps:hs,frameOrbitChecks:frameCount,constants,norms:normCount,mixed:mixCount}}
  add(e);for(let i=0;i<queue.length;i++)for(let g of gens)add(mul(queue[i],g));
  result.orbitRank=queue.length;result.conjugations=tested.size;result.frameOrbitChecks=frameCount;result.constants=constants;result.norms=normCount;result.mixed=mixCount;result.orbit=queue;
  return result;
}
// Optional deterministic gzip/CRC reader for JS runtimes without Node's zlib.
function gunzipPortable(s) {
  const a=Uint8Array.fromBase64(s), out=new Uint8Array(new DataView(a.buffer,a.byteOffset+a.length-4,4).getUint32(0,true));
  if(a[0]!==31||a[1]!==139||a[2]!==8||a[3]!==0)throw Error("unsupported gzip");
  let p=10,b=0,n=0,k=0;
  function get(m){while(n<m){b|=a[p++]<<n;n+=8}const v=b&((1<<m)-1);b>>>=m;n-=m;return v}
  function huff(lens){let max=Math.max(...lens), c=new Uint32Array(max+1),next=new Uint32Array(max+1);for(const l of lens)if(l)c[l]++;for(let i=1;i<=max;i++)next[i]=(next[i-1]+c[i-1])<<1;let tab=new Uint32Array(1<<max);for(let i=0;i<lens.length;i++){let l=lens[i];if(!l)continue;let z=next[l]++,r=0;for(let j=0;j<l;j++)r=(r<<1)|((z>>j)&1);for(let j=r;j<tab.length;j+=1<<l)tab[j]=(i<<5)|l}return [max,tab]}
  function sym(h){const [m,t]=h;while(n<m){b|=a[p++]<<n;n+=8}const x=t[b&((1<<m)-1)],l=x&31;if(!l)throw Error("bad Huffman");b>>>=l;n-=l;return x>>>5}
  let final=0;
  const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  do{final=get(1);const type=get(2);if(type===0){get(n%8);const len=get(16);if((len^65535)!==get(16))throw Error("bad stored");for(let i=0;i<len;i++)out[k++]=get(8);continue}let hl,hd;if(type===1){hl=huff(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));hd=huff(Array(32).fill(5))}else if(type===2){let nl=get(5)+257,nd=get(5)+1,nc=get(4)+4,cl=Array(19).fill(0),ord=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];for(let i=0;i<nc;i++)cl[ord[i]]=get(3);const ch=huff(cl),ll=[];while(ll.length<nl+nd){let x=sym(ch);if(x<16)ll.push(x);else{let z=x===16?ll.at(-1):0,count=x===16?get(2)+3:x===17?get(3)+3:get(7)+11;while(count--)ll.push(z)}}hl=huff(ll.slice(0,nl));hd=huff(ll.slice(nl))}else throw Error("bad block");while(true){let x=sym(hl);if(x<256){out[k++]=x;continue}if(x===256)break;x-=257;let len=lb[x]+get(le[x]),d=sym(hd),dist=db[d]+get(de[d]);if(dist>k||k+len>out.length)throw Error("bad copy");for(let i=0;i<len;i++)out[k]=out[k++-dist]}}while(!final);
  if(k!==out.length)throw Error("size mismatch");
  let crc=~0;for(const v of out){crc^=v;for(let j=0;j<8;j++)crc=(crc>>>1)^((crc&1)?0xedb88320:0)}if((~crc>>>0)!==new DataView(a.buffer,a.byteOffset+a.length-8,4).getUint32(0,true))throw Error("CRC mismatch");
  let txt="";for(let i=0;i<out.length;i+=32768)txt+=String.fromCharCode(...out.subarray(i,i+32768));return txt
}
if(typeof module!=='undefined') module.exports=replay240;
if(typeof require!=='undefined' && require.main===module){const fs=require('node:fs'),zlib=require('node:zlib');const [dual,frame,mode]=process.argv.slice(2);if(!dual||!frame)throw Error('usage: node agent05_exp240_replay.js sample.dual.gz frame.jsonl.gz [partial|full]');const read=p=>zlib.gunzipSync(fs.readFileSync(p)).toString('utf8');console.log(JSON.stringify(replay240(read(dual),read(frame),mode||'full'),null,2));}
