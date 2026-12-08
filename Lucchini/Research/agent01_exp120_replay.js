// Independent replay for PR #93, used as a dual nonmembership certificate for #96.
// No dependencies in verify(); the CLI uses Node's gzip reader.
// All assertions are explicit (not removable by a release-mode switch).
function verify(dualText, frameText, log = console.log, phase = "all", orbitInput = null) {
  const need=(b,msg)=>{if(!b) throw Error(msg)};
  const d=173, n=30721, W=6, N=15360, E=3*N;
  const gf=(a,b)=>{let x=(b&1?a:0)^(b&2?a<<1:0);return x^(x&4?7:0)};
  const dec=x=>[x&3,x>>2&3,x>>4&3,x>>6&3], enc=a=>a.reduce((v,x,i)=>v|(x<<(2*i)),0);
  const det=x=>{let [a,b,c,d]=dec(x);return gf(a,d)^gf(b,c)};
  const mm=(x,y)=>{let [a,b,c,d]=dec(x),[u,v,w,z]=dec(y);return enc([gf(a,u)^gf(b,w),gf(a,v)^gf(b,z),gf(c,u)^gf(d,w),gf(c,v)^gf(d,z)])};
  const H=Array.from({length:256},(_,i)=>i).filter(i=>det(i)===1), hi=new Int16Array(256).fill(-1);
  H.forEach((x,i)=>hi[x]=i); need(H.length===60,"H order");
  const hm=H.map(a=>H.map(b=>hi[mm(a,b)])), act=H.map(x=>Array.from({length:256},(_,y)=>{
    let [a,b,c,d]=dec(x),[u,v,w,z]=dec(y);
    return enc([gf(a,u)^gf(b,v),gf(c,u)^gf(d,v),gf(a,w)^gf(b,z),gf(c,w)^gf(d,z)])
  }));
  const mul=(a,b)=>(hm[a>>8][b>>8]<<8)|((a&255)^act[a>>8][b&255]);
  const e=hi[65]<<8, gens=[e|65,hi[84]<<8,hi[148]<<8];
  const ivH=H.map((_,i)=>hm[i].indexOf(e>>8)), invq=x=>{let h=ivH[x>>8];return (h<<8)|act[h][x&255]};
  const bad=x=>{if((x>>8)===(e>>8)&&det(x&255))return false;let y=mul(x,x);return mul(y,y)===e};
  const q=[e], idx=new Int32Array(N).fill(-1), paths=[[]], right=new Int32Array(E), left=new Int32Array(E), tree=new Uint8Array(E);
  idx[e]=0;
  for(let i=0;i<q.length;i++)for(let j=0;j<3;j++){
    let y=mul(q[i],gens[j]), k=3*i+j;
    if(idx[y]<0){idx[y]=q.length;q.push(y);paths.push([...paths[i],j+1]);tree[k]=1}
    right[k]=idx[y];left[3*idx[y]+j]=i;
  }
  need(q.length===N,"generation");
  const inv=w=>w.slice().reverse().map(x=>-x);
  const pow=(w,k)=>Array.from({length:k},()=>w).flat();
  const chord=new Int32Array(E).fill(-1), words=[];
  for(let k=0;k<E;k++)if(!tree[k]){
    chord[k]=words.length; words.push([...paths[Math.floor(k/3)],k%3+1,...inv(paths[right[k]])])
  }
  need(words.length===n,"Schreier rank");
  const endpoint=(start,w)=>{for(let a of w)start=(a>0?right:left)[3*start+Math.abs(a)-1];return start};
  const support=v=>{let a=[];for(let k=0;k<W;k++){let x=v[k]>>>0;while(x){let b=31-Math.clz32(x&-x);a.push(k*32+b);x=(x&(x-1))>>>0}}return a};
  const parity=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
  const dot=(a,b,ao=0,bo=0)=>parity((a[ao]&b[bo])^(a[ao+1]&b[bo+1])^(a[ao+2]&b[bo+2])^(a[ao+3]&b[bo+3])^(a[ao+4]&b[bo+4])^(a[ao+5]&b[bo+5]));
  const set=(a,i)=>a[i>>>5]^=1<<(i&31);
  const decode=words=>{need(words.length===3,"hex width");let v=new Uint32Array(W);words.forEach((s,i)=>{need(/^[0-9a-fA-F]{1,16}$/.test(s),"hex");let b=BigInt("0x"+s);v[i*2]=Number(b&0xffffffffn);v[i*2+1]=Number(b>>32n)});need((v[5]>>>13)===0,"unused bits");return v};
  const lines=dualText.trim().split(/\r?\n/);
  need(lines.length===n+d+2&&lines[0].trim()==="crown-central-dual-v1 173 30721","dual header");
  const square=decode(lines[1].trim().split(/\s+/)), cross=lines.slice(2,2+d).map(x=>decode(x.trim().split(/\s+/)));
  const polar=cross.map(x=>x.slice());
  for(let i=0;i<d;i++)for(let j of support(cross[i])){need(j<i,"triangular");set(polar[j],i)}
  const pm=new Uint32Array(n*W), masks=new Uint32Array(n*W), central=new Uint8Array(n), flips=new Uint8Array(n), chosen=new Int32Array(d).fill(-1);
  const makeMask=(v,m,sq)=>{let r=new Uint32Array(W);for(let i=0;i<d;i++)if(dot(m[i],v))set(r,i);if(sq)for(let j=0;j<W;j++)r[j]^=v[j]&sq[j];return r};
  const colbytes=Array.from({length:d},()=>new Uint8Array(Math.ceil(n/8)));
  for(let i=0;i<n;i++){
    let [s,...hex]=lines[i+d+2].trim().split(/\s+/);need(s==="0"||s==="1","scalar");
    const v=decode(hex), m=makeMask(v,cross,square), supp=support(v);pm.set(v,W*i);masks.set(m,W*i);central[i]=+s;flips[i]=dot(v,m);
    if(supp.length===1&&chosen[supp[0]]<0)chosen[supp[0]]=i;
    for(let j of supp)colbytes[j][i>>>3]|=1<<(i&7);
  }
  need(chosen.every(i=>i>=0),"parity surjective");
  const out=new Uint32Array(W);
  // Evaluate a genuine signed path, including all negative-letter square corrections.
  function ev(start,w) {
    let v0=0,v1=0,v2=0,v3=0,v4=0,v5=0,z=0, pos=start;
    for(let a of w){
      let j=Math.abs(a)-1,k;
      if(a>0){k=3*pos+j;pos=right[k]}else{pos=left[3*pos+j];k=3*pos+j}
      let i=chord[k];if(i<0)continue;let t=W*i;
      z^=central[i]^parity((v0&masks[t])^(v1&masks[t+1])^(v2&masks[t+2])^(v3&masks[t+3])^(v4&masks[t+4])^(v5&masks[t+5]));
      if(a<0)z^=flips[i];
      v0^=pm[t];v1^=pm[t+1];v2^=pm[t+2];v3^=pm[t+3];v4^=pm[t+4];v5^=pm[t+5];
    }
    out[0]=v0;out[1]=v1;out[2]=v2;out[3]=v3;out[4]=v4;out[5]=v5;return z;
  }
  const iszero=()=>out.every(x=>!x);
  need(ev(0,[1,1,1,1])===1&&iszero(),"marked target");
  const table=cols=>{
    let tab=new Uint32Array(24*256*W);
    for(let k=0;k<24;k++)for(let b=1;b<256;b++){
      let j=31-Math.clz32(b&-b),prev=b&(b-1),dst=(k*256+b)*W,src=(k*256+prev)*W, c=cols[k*8+j];
      for(let i=0;i<W;i++)tab[dst+i]=tab[src+i]^(c?c[i]:0)
    }return tab;
  };
  const apply=(tab,v,off=0)=>{let r=new Uint32Array(W);for(let k=0;k<24;k++){let a=(v[off+(k>>>2)]>>>((k&3)*8))&255,t=(k*256+a)*W;for(let j=0;j<W;j++)r[j]^=tab[t+j]}return r};
  const basisWords=Array.from(chosen,i=>words[i]);
  const reps=[],seen=new Uint8Array(N);let nb=0,ni=0,n4=0;
  for(let x=0;x<N;x++)if(bad(x)&&x!==e){nb++;if(mul(x,x)===e)ni++;else n4++;
    if(!seen[x]){reps.push(x);let queue=[x];seen[x]=1;for(let i=0;i<queue.length;i++)for(let g of gens){let y=mul(mul(g,queue[i]),invq(g));need(bad(y),"bad conjugacy");if(!seen[y]){seen[y]=1;queue.push(y)}}}
  }
  need(nb===3915&&ni===315&&n4===3600&&reps.length===21,"bad class coverage");
  log("group and marked target PASS; bad involutions "+ni+", order four "+n4+", reps "+reps.length);
  // Verify equivariance on the entire original parity basis, not just selected words.
  for(let g of gens){
    let start=idx[g], cols=basisWords.map(w=>{ev(start,w);return out.slice()}), tab=table(cols);
    for(let i=0;i<n;i++){ev(start,words[i]);let expect=apply(tab,pm,W*i);if(!expect.every((x,k)=>x===out[k]))throw Error("parity equivariance "+i)}
  }
  log("parity equivariance PASS "+(3*n));
  if(phase==="pre")return {checks:3*n, bad:nb, target:1};
  const frame=(phase==="orbit"||phase==="pair-part")?[]:frameText.trim().split(/\r?\n/).map(l=>JSON.parse(l));
  if(phase!=="orbit"&&phase!=="pair-part")need(frame.length===n-d,"frame length");
  const frame4=frame.map(w=>{need(Array.isArray(w)&&w.every(x=>Number.isInteger(x)&&x!==0&&Math.abs(x)<=3),"word alphabet");need(bad(q[endpoint(0,w)]),"genuine forbidden word");return pow(w,4)});
  // Rank of original parities by an independent packed uint32 Gaussian elimination.
  if(phase==="all"||phase==="rank"){
    const piv=new Array(n), size=Math.ceil(n/32);let rank=0,steps=0;
    for(let w of frame4){
      let row=new Uint32Array(size), pos=0;
      for(let a of w){let j=Math.abs(a)-1,k;if(a>0){k=3*pos+j;pos=right[k]}else{pos=left[3*pos+j];k=3*pos+j}let i=chord[k];if(i>=0)set(row,i)}
      need(pos===0,"frame closed");
      let added=false;
      for(let k=size-1;k>=0&&!added;k--)while(row[k]){let j=32*k+31-Math.clz32(row[k]), p=piv[j];if(!p){let data=row.slice(0,k+1), nz=[];for(let i=0;i<=k;i++)if(data[i])nz.push(i);piv[j]={data,nz:nz.length*3<k?Int32Array.from(nz):null};rank++;added=true;break}steps++;if(p.nz){for(let i of p.nz)row[i]^=p.data[i]}else{let i=0,a=p.data;for(;i+7<=k;i+=8){row[i]^=a[i];row[i+1]^=a[i+1];row[i+2]^=a[i+2];row[i+3]^=a[i+3];row[i+4]^=a[i+4];row[i+5]^=a[i+5];row[i+6]^=a[i+6];row[i+7]^=a[i+7]}for(;i<=k;i++)row[i]^=a[i]}} // stop outer scan after a new pivot
      need(added,"dependent frame");if(rank%5000===0)log("rank "+rank+" elimination steps "+steps);
    }
    need(rank===n-d,"frame rank");log("frame rank PASS "+rank+" elimination steps "+steps);
    if(phase==="rank")return {rank}
  }
  // Exact packed arbitrary-precision XOR rank, no machine-word pivot scans inside XOR.
  if(phase==="rank-bigint"){
    const piv=new Array(n),sh=Array.from({length:Math.ceil(n/32)},(_,i)=>BigInt(32*i));
    let rank=0,steps=0;
    for(let w of frame4){
      let row=0n,pos=0;
      for(let a of w){let j=Math.abs(a)-1,k;if(a>0){k=3*pos+j;pos=right[k]}else{pos=left[3*pos+j];k=3*pos+j}let i=chord[k];if(i>=0)row^=1n<<BigInt(i)}
      need(pos===0&&row!==0n,"frame closed/nonempty");
      let added=false;
      let len=row.toString(16).length,k=(len-1)>>>3;
      while(row){
        let x=Number(row>>sh[k])>>>0;
        if(!x){k--;continue}
        let j=k*32+31-Math.clz32(x);
        if(piv[j]===undefined){piv[j]=row;rank++;added=true;break}
        row^=piv[j];steps++;
      }
      need(added,"dependent frame");
      if(rank%5000===0)log("bigint rank "+rank+" XORs "+steps);
    }
    log("bigint frame rank PASS "+rank+" XORs "+steps);return {rank,steps};
  }
  // Exact sparse incidence elimination with unit-column priority.
  if(phase==="rank-sparse"){
    const rows=[], cols=Array.from({length:n},()=>new Set());
    for(let w of frame4){
      let a=new Set(),pos=0;
      for(let x of w){let j=Math.abs(x)-1,k;if(x>0){k=3*pos+j;pos=right[k]}else{pos=left[3*pos+j];k=3*pos+j}let i=chord[k];if(i>=0){if(a.has(i))a.delete(i);else a.add(i)}}
      need(pos===0&&a.size>0,"frame closed/nonempty");
      let i=rows.length;rows.push(a);for(let c of a)cols[c].add(i);
    }
    const heap=[],unit=[];let rank=0,xors=0;
    function push(i){let v=rows[i].size*n+i,k=heap.length;heap.push(v);while(k){let p=(k-1)>>1;if(heap[p]<=v)break;heap[k]=heap[p];k=p}heap[k]=v}
    function pop(){let v=heap[0],x=heap.pop();if(heap.length){let k=0;while(2*k+1<heap.length){let j=2*k+1;if(j+1<heap.length&&heap[j+1]<heap[j])j++;if(heap[j]>=x)break;heap[k]=heap[j];k=j}heap[k]=x}return v}
    rows.forEach((_,i)=>push(i));cols.forEach((a,i)=>{if(a.size===1)unit.push(i)});
    while(rank<rows.length){
      let i=-1,c=-1;
      while(unit.length){let j=unit.pop();if(cols[j].size===1){c=j;i=cols[j].values().next().value;break}}
      if(i<0){while(heap.length){let v=pop(),j=v%n;if(rows[j]&&rows[j].size===Math.floor(v/n)){i=j;break}}need(i>=0&&rows[i].size>0,"dependent frame");
        for(let j of rows[i])if(c<0||cols[j].size<cols[c].size)c=j;
      }
      let a=rows[i];need(a&&a.has(c),"pivot incidence");
      const others=Array.from(cols[c]);rows[i]=null;
      for(let j of a){cols[j].delete(i);if(cols[j].size===1)unit.push(j)}
      for(let k of others)if(k!==i){let b=rows[k];need(b&&b.has(c),"row incidence");for(let j of a){if(b.has(j)){b.delete(j);cols[j].delete(k);if(cols[j].size===1)unit.push(j)}else{b.add(j);cols[j].add(k)}}need(b.size>0,"dependent frame");push(k);xors++}
      need(cols[c].size===0,"pivot column cleared");rank++;if(rank%5000===0)log("sparse rank "+rank+" row XORs "+xors);
    }
    log("sparse frame rank PASS "+rank+" row XORs "+xors);return {rank,xors}
  }
  const bytesBig=a=>{let s="";for(let i=a.length-1;i>=0;i--)s+=a[i].toString(16).padStart(2,"0");return BigInt("0x"+(s||"0"))};
  const columns=colbytes.map(bytesBig);
  const sig=h=>{
    let start=idx[h], raw=new Uint8Array(Math.ceil(n/8)), bvs=new Array(d), bz=new Uint8Array(d);
    for(let i=0;i<d;i++){bz[i]=ev(start,basisWords[i]);bvs[i]=out.slice()}
    for(let i=0;i<n;i++)if(ev(start,words[i]))raw[i>>>3]|=1<<(i&7);
    let offset=bytesBig(raw), form=new Uint8Array(Math.ceil(d*(d+1)/16)), ms=bvs.map(v=>makeMask(v,cross,square));
    const fb=i=>{form[i>>>3]|=1<<(i&7)};
    for(let i=0;i<d;i++){
      if(bz[i])offset^=columns[i];if(dot(bvs[i],ms[i]))fb(i);
      for(let j=0;j<i;j++){let a=dot(bvs[j],ms[i]),b=dot(bvs[i],ms[j]);if(a)offset^=columns[j]&columns[i];if(a^b)fb(d+i*(i-1)/2+j)}
    }
    return offset|(bytesBig(form)<<BigInt(n));
  };
  let orbit=orbitInput,visited=0;
  if(phase==="all"||phase==="orbit"){
    const piv=new Map(), seenh=new Set();orbit=[];
    const add=h=>{if(seenh.has(h))return;seenh.add(h);let y=sig(h);while(y){let t=y.toString(16),p=(t.length-1)*4+31-Math.clz32(parseInt(t[0],16));if(!piv.has(p)){piv.set(p,y);orbit.push(h);return}y^=piv.get(p)}};
    add(e);for(let i=0;i<orbit.length;i++){for(let g of gens)add(mul(orbit[i],g));if((i+1)%10===0)log("orbit processed "+(i+1)+" rank "+orbit.length)}
    visited=seenh.size;log("full signature orbit PASS rank "+orbit.length+" visits "+visited);
    need(orbit.length===66,"unexpected orbit rank");
    if(phase==="orbit")return {orbit,visited}
  }
  need(Array.isArray(orbit)&&orbit.length>0&&orbit.length<=66,"orbit required");if(phase==="all"||phase==="frame")need(orbit.length===66,"full orbit required");
  // This phase can be replayed in separate invocations for the exact same orbit.
  if(phase==="all"||phase==="frame"||phase==="frame-part"){
    let count=0;
    for(let h of orbit){let start=idx[h];for(let w of frame4){if(ev(start,w)!==0||!iszero())throw Error("frame value "+h+" "+count);count++}if(count%(11*frame4.length)===0)log("frame values "+count)}
    log("full frame vanishing PASS "+count);if(phase==="frame"||phase==="frame-part")return {count,orbitCount:orbit.length}
  }
  const omegaTable=table(Array.from({length:d},(_,i)=>makeMask(Uint32Array.from({length:W},(_,j)=>j===(i>>>5)?1<<(i&31):0),cross,square)));
  const polarTable=table(Array.from({length:d},(_,i)=>makeMask(Uint32Array.from({length:W},(_,j)=>j===(i>>>5)?1<<(i&31):0),polar)));
  let constants=0,norms=0,pairs=0;
  for(let x of reps){
    let t=paths[idx[x]], t4=pow(t,4);
    const conjugates=basisWords.map(w=>Array.from({length:4},(_,k)=>{let p=pow(t,k);return [...p,...w,...inv(p)]}));
    for(let h of orbit){
      let start=idx[h];need(ev(start,t4)===0&&iszero(),"constant "+x+" "+h);constants++;
      const vv=[],pp=[];
      for(let i=0;i<d;i++){
        let s=0,v=new Uint32Array(W), vs=[], ps=[];
        for(let w of conjugates[i]){let z=ev(start,w), u=out.slice();s^=z^dot(v,apply(omegaTable,u));for(let j=0;j<W;j++)v[j]^=u[j];vs.push(u);ps.push(apply(polarTable,u))}
        need(s===0&&v.every(z=>!z),"single "+x+" "+h+" "+i);norms++;vv.push(vs);pp.push(ps)
      }
      for(let i=0;i<d;i++){
        let [u0,u1,u2,u3]=vv[i], a=u3.map((v,j)=>v^u2[j]^u1[j]),b=u3.map((v,j)=>v^u2[j]);
        for(let j=0;j<d;j++){let [p0,p1,p2]=pp[j];if(dot(a,p0)^dot(b,p1)^dot(u3,p2))throw Error("mixed "+x+" "+h+" "+i+" "+j);pairs++}
      }
    }
    log("rep "+x+" PASS; pairs "+pairs)
  }
  need(constants===21*orbit.length&&norms===21*orbit.length*d&&pairs===21*orbit.length*d*d,"complete counts for supplied orbit");
  return {constants,norms,pairs,orbit,visited,conclusion:phase==="all"?"SURVIVES in full #96 augmented closure via exact dual certificate and marking pullback":"PARTIAL PHASE: supplied orbit maps only"};
}
if(typeof module!=="undefined")module.exports={verify};
if(typeof require!=="undefined"&&typeof module!=="undefined"&&require.main===module){
 const fs=require("fs"),z=require("zlib"),p=process.argv.slice(2);
 if(p.length!==2)throw Error("usage: node agent01_exp120_replay.js sample.dual.gz frame.jsonl.gz");
 const read=x=>z.gunzipSync(fs.readFileSync(x)).toString("utf8");
 console.log(JSON.stringify(verify(read(p[0]),read(p[1]))));
}

// Portable base64/gzip input adapter for runtimes without Node zlib; CRC32 checked.
function unzip(s){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",lut=new Int16Array(128).fill(-1);for(let i=0;i<64;i++)lut[alphabet.charCodeAt(i)]=i;
 let a=new Uint8Array(Math.ceil(s.length*3/4)),k=0,b=0,t=0;for(let i=0;i<s.length;i++){let x=lut[s.charCodeAt(i)];if(x>=0){b=b<<6|x;t+=6;if(t>=8){t-=8;a[k++]=b>>t&255}}}a=a.subarray(0,k);
 if(a[0]!==31||a[1]!==139||a[2]!==8||a[3]!==0)throw Error("gzip header");
 const le=i=>(a[i]|a[i+1]<<8|a[i+2]<<16|a[i+3]<<24)>>>0, out=new Uint8Array(le(k-4));
 let p=10,buf=0,nb=0,pos=0;
 function get(n){while(nb<n){buf|=a[p++]<<nb;nb+=8}let v=buf&((1<<n)-1);buf>>>=n;nb-=n;return v}
 function tree(ls){let m=Math.max(...ls),ct=new Int32Array(m+1),next=new Int32Array(m+1),tab=new Int32Array(1<<m);for(let l of ls)if(l)ct[l]++;let c=0;for(let l=1;l<=m;l++){c=(c+ct[l-1])<<1;next[l]=c}for(let j=0;j<ls.length;j++){let l=ls[j];if(!l)continue;let x=next[l]++,r=0;for(let i=0;i<l;i++){r=r<<1|(x&1);x>>>=1}for(let i=r;i<tab.length;i+=1<<l)tab[i]=(j<<4)|l}return [m,tab]}
 function dec(tr){let [m,tab]=tr;while(nb<m){buf|=a[p++]<<nb;nb+=8}let v=tab[buf&((1<<m)-1)],l=v&15;if(!l)throw Error("bad huffman");buf>>>=l;nb-=l;return v>>>4}
 const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],lext=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=Array.from({length:30},(_,i)=>i<4?0:(i>>1)-1);
 let final;do{final=get(1);let typ=get(2),lt,dt;if(typ===0){get(nb%8);let len=get(16),neg=get(16);if((len^neg)!==65535)throw Error("stored len");for(let i=0;i<len;i++)out[pos++]=get(8);continue}
 if(typ===1){lt=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));dt=tree(Array(32).fill(5))}
 else if(typ===2){let hl=get(5)+257,hd=get(5)+1,hc=get(4)+4,ls=Array(19).fill(0),ord=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];for(let i=0;i<hc;i++)ls[ord[i]]=get(3);let tr=tree(ls),lens=[];while(lens.length<hl+hd){let v=dec(tr);if(v<16)lens.push(v);else{let n=v===16?get(2)+3:v===17?get(3)+3:get(7)+11,x=v===16?lens[lens.length-1]:0;while(n--)lens.push(x)}}lt=tree(lens.slice(0,hl));dt=tree(lens.slice(hl))}
 else throw Error("block");
 for(;;){let v=dec(lt);if(v<256){out[pos++]=v;continue}if(v===256)break;let i=v-257,len=lb[i]+get(lext[i]),j=dec(dt),dist=db[j]+get(de[j]);if(dist>pos||pos+len>out.length)throw Error("lz bounds");while(len--){out[pos]=out[pos-dist];pos++}}
 }while(!final);
 if(pos!==out.length)throw Error("gzip size "+pos+" "+out.length);
 let crc=0xffffffff;for(let v of out){crc^=v;for(let j=0;j<8;j++)crc=(crc>>>1)^((crc&1)?0xedb88320:0)}if(((crc^0xffffffff)>>>0)!==le(k-8))throw Error("CRC");
 let txt="";for(let i=0;i<out.length;i+=16384)txt+=String.fromCharCode(...out.subarray(i,i+16384));return txt
}
