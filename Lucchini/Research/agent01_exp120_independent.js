// Independent exact checker for PR #93 portable exponent-120 certificate.
// Node.js: node this-file.js sample.dual.gz frame.jsonl.gz [base|orbit|rank|full]
function gunzip64(s) {
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const tab=new Int16Array(128).fill(-1);for(let i=0;i<64;i++)tab[alphabet.charCodeAt(i)]=i;
 let b=new Uint8Array(s.length*3/4|0),n=0,a=0,k=0;
 for(let i=0;i<s.length;i++){let v=tab[s.charCodeAt(i)];if(v>=0){a=(a<<6)|v;k+=6;if(k>=8){k-=8;b[n++]=(a>>k)&255;}}}
 b=b.subarray(0,n); if(b[0]!==31||b[1]!==139||b[2]!==8||b[3]!==0)throw Error("gzip header");
 let p=10,buf=0,nb=0;
 const get=(k)=>{while(nb<k){if(p>=n)throw Error("eof");buf|=b[p++]<<nb;nb+=8;}let v=buf&((1<<k)-1);buf>>>=k;nb-=k;return v;};
 const size=(b[n-4]|b[n-3]<<8|b[n-2]<<16|b[n-1]<<24)>>>0;
 const out=new Uint8Array(size);let o=0;
 function tree(lens){let max=Math.max(...lens),counts=new Uint32Array(max+1),next=new Uint32Array(max+1);for(let l of lens)if(l)counts[l]++;let c=0;for(let l=1;l<=max;l++){c=(c+counts[l-1])*2;next[l]=c;}let t=new Uint32Array(1<<max);for(let i=0;i<lens.length;i++){let l=lens[i];if(!l)continue;let x=next[l]++,r=0;for(let j=0;j<l;j++)r=(r<<1)|((x>>j)&1);for(let j=r;j<t.length;j+=1<<l)t[j]=(i<<5)|l;}return [t,max];}
 function sym([t,max]){while(nb<max){buf|=b[p++]<<nb;nb+=8;}let v=t[buf&((1<<max)-1)],l=v&31;if(!l)throw Error("huffman");buf>>>=l;nb-=l;return v>>>5;}
 const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
 let last;
 do{last=get(1);let type=get(2);if(type===0){get(nb%8);let len=get(16),nl=get(16);if((len^nl)!==65535)throw Error("stored");while(len--)out[o++]=get(8);continue;}
 let lit,dist;if(type===1){lit=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));dist=tree(Array(32).fill(5));}else if(type===2){let hl=get(5)+257,hd=get(5)+1,hc=get(4)+4,cl=Array(19).fill(0),order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];for(let i=0;i<hc;i++)cl[order[i]]=get(3);let ct=tree(cl),lens=[];while(lens.length<hl+hd){let x=sym(ct);if(x<16)lens.push(x);else{let v=x===16?lens[lens.length-1]:0,r=x===16?get(2)+3:x===17?get(3)+3:get(7)+11;while(r--)lens.push(v);}}if(lens.length!==hl+hd)throw Error("length");lit=tree(lens.slice(0,hl));dist=tree(lens.slice(hl));}else throw Error("type");
 while(true){let x=sym(lit);if(x<256){out[o++]=x;continue;}if(x===256)break;x-=257;let len=lb[x]+get(le[x]),d=sym(dist),off=db[d]+get(d<4?0:(d>>1)-1);if(!off||off>o||o+len>size)throw Error("copy");while(len--){out[o]=out[o-off];o++;}}
 }while(!last);
 if(o!==size)throw Error("gzip size");
 let crc=~0;for(let x of out){crc^=x;for(let i=0;i<8;i++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}if((~crc>>>0)!==((b[n-8]|b[n-7]<<8|b[n-6]<<16|b[n-5]<<24)>>>0))throw Error("gzip CRC");
 let parts=[];for(let i=0;i<out.length;i+=8192)parts.push(String.fromCharCode(...out.subarray(i,i+8192)));return parts.join("");
}
function audit(dualText,frameText,mode="full",providedOrbit=null) {
 const chunk=/^chunk:(\d+):(\d+)$/.exec(mode);
 const startTime=Date.now(),check=(x,msg)=>{if(!x)throw Error(msg);};
 const parity=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1;};
 const dot=(a,b)=>parity((a[0]&b[0])^(a[1]&b[1])^(a[2]&b[2])^(a[3]&b[3])^(a[4]&b[4])^(a[5]&b[5]));
 const xors=(a,b)=>a.map((x,i)=>(x^b[i])>>>0), zero=a=>!(a[0]|a[1]|a[2]|a[3]|a[4]|a[5]), bit=(a,i)=>(a[i>>>5]>>>(i&31))&1;
 const readVec=xs=>{let a=[];for(let w of xs){let v=BigInt("0x"+w);a.push(Number(v&0xffffffffn),Number(v>>32n));}check(a.length===6,"vector length");return a;};
 const lines=dualText.trim().split(/\n/),[tag,ds,ns]=lines[0].trim().split(/\s+/),d=+ds,n=+ns;check(tag==="crown-central-dual-v1"&&d===173&&n===30721&&lines.length===n+d+2,"dual header");
 const sq=readVec(lines[1].trim().split(/\s+/)),cross=lines.slice(2,2+d).map(s=>readVec(s.trim().split(/\s+/)));
 for(let i=0;i<192;i++){if(i>=d)check(!bit(sq,i),"square padding");if(i<d)for(let j=i;j<192;j++)check(!bit(cross[i],j),"cross triangular");}
 const mask=v=>{let m=v.map((x,i)=>(x&sq[i])>>>0);for(let i=0;i<d;i++)if(dot(cross[i],v))m[i>>>5]^=1<<(i&31);return m;};
 const polar=cross.map(a=>a.slice());for(let i=0;i<d;i++)for(let j=0;j<i;j++)if(bit(cross[i],j))polar[j][i>>>5]^=1<<(i&31);
 const pmask=v=>{let m=Array(6).fill(0);for(let i=0;i<d;i++)if(dot(polar[i],v))m[i>>>5]^=1<<(i&31);return m;};
 const images=lines.slice(2+d).map(s=>{let [z,...w]=s.trim().split(/\s+/),v=readVec(w);check(z==="0"||z==="1","scalar");for(let i=d;i<192;i++)check(!bit(v,i),"image padding");let m=mask(v);return [v,+z,m,dot(v,m)];});
 const fm=(a,b)=>{let c=(b&1?a:0)^(b&2?a<<1:0);return c^(c&4?7:0);};
 const dec=x=>[x&3,(x>>>2)&3,(x>>>4)&3,(x>>>6)&3],enc=a=>a[0]|a[1]<<2|a[2]<<4|a[3]<<6;
 const det=x=>{let [a,b,c,e]=dec(x);return fm(a,e)^fm(b,c);};
 const H=Array.from({length:256},(_,i)=>i).filter(x=>det(x)===1),hi=new Map(H.map((x,i)=>[x,i]));
 const mat=(x,y)=>{let [a,b,c,e]=dec(x),[u,v,w,t]=dec(y);return enc([fm(a,u)^fm(b,w),fm(a,v)^fm(b,t),fm(c,u)^fm(e,w),fm(c,v)^fm(e,t)]);};
 const act=(x,y)=>{let [a,b,c,e]=dec(x),[u,v,w,t]=dec(y);return enc([fm(a,u)^fm(b,v),fm(c,u)^fm(e,v),fm(a,w)^fm(b,t),fm(c,w)^fm(e,t)]);};
 const hm=H.map(x=>H.map(y=>hi.get(mat(x,y)))),ac=H.map(x=>Array.from({length:256},(_,y)=>act(x,y)));
 const mul=(x,y)=>(hm[x>>>8][y>>>8]<<8)|((x&255)^ac[x>>>8][y&255]);
 const e=hi.get(65)<<8,gens=[e|65,hi.get(84)<<8,hi.get(148)<<8],N=15360,E=N*3;
 const qs=[e],index=new Int32Array(N).fill(-1),words=[[]],right=new Int32Array(E),left=new Int32Array(E),tree=new Uint8Array(E);index[e]=0;
 for(let i=0;i<qs.length;i++)for(let j=0;j<3;j++){let q=mul(qs[i],gens[j]);if(index[q]<0){index[q]=qs.length;qs.push(q);words.push([...words[i],j+1]);tree[3*i+j]=1;}right[3*i+j]=index[q];left[3*index[q]+j]=i;}
 check(qs.length===N,"group size");
 const chord=new Int32Array(E).fill(-1),genWords=[],chosen=new Array(d).fill(-1),invWord=w=>w.slice().reverse().map(x=>-x);
 for(let a=0;a<E;a++)if(!tree[a]){let i=genWords.length;chord[a]=i;genWords.push([...words[a/3|0],a%3+1,...invWord(words[right[a]])]);let v=images[i][0];for(let j=0;j<d;j++)if(bit(v,j)){let k=v.slice();k[j>>>5]^=1<<(j&31);if(zero(k)&&chosen[j]<0)chosen[j]=i;break;}}
 check(genWords.length===n&&chosen.every(i=>i>=0),"basis");
 const data=new Uint32Array(E*14);
 for(let a=0;a<E;a++)if(chord[a]>=0){let [v,z,m,diag]=images[chord[a]],p=14*a;data.set(v,p);data.set(m,p+6);data[p+12]=z;data[p+13]=diag;}
 function ev(start,w,repeat=1){let v0=0,v1=0,v2=0,v3=0,v4=0,v5=0,z=0,s=start;for(let r=0;r<repeat;r++)for(let a of w){let j=Math.abs(a)-1,k;if(a>0){k=3*s+j;s=right[k];}else{s=left[3*s+j];k=3*s+j;}let p=14*k;z^=data[p+12]^parity((v0&data[p+6])^(v1&data[p+7])^(v2&data[p+8])^(v3&data[p+9])^(v4&data[p+10])^(v5&data[p+11]));if(a<0)z^=data[p+13];v0^=data[p];v1^=data[p+1];v2^=data[p+2];v3^=data[p+3];v4^=data[p+4];v5^=data[p+5];}check(s===start,"not closed");return [[v0>>>0,v1>>>0,v2>>>0,v3>>>0,v4>>>0,v5>>>0],z];}
 function end(w){let s=0;for(let a of w)s=(a>0?right:left)[3*s+Math.abs(a)-1];return s;}
 const bad=q=>{if(q===e)return true;if(q>>>8===e>>>8&&det(q&255))return false;let x=mul(q,q);return mul(x,x)===e;};
 const inv=qs.map((q,i)=>qs[end(invWord(words[i]))]);for(let i=0;i<N;i++)check(mul(qs[i],inv[i])===e,"inverse");
 const seen=new Set(),reps=[];let badCount=0;for(let q of qs)if(bad(q)&&q!==e){badCount++;if(!seen.has(q)){reps.push(q);for(let i=0;i<N;i++)seen.add(mul(mul(qs[i],q),inv[i]));}}
 check(badCount===3915&&reps.length===21&&seen.size===3915,"forbidden coverage");
 let t=ev(0,[1],4);check(zero(t[0])&&t[1]===1,"target");
 // Verify equivariance directly on all original basis words, not on a sampled set.
 for(let g of gens){let s=index[g],cols=chosen.map(i=>ev(s,genWords[i])[0]);for(let i=0;i<n;i++){let v=images[i][0],exp=Array(6).fill(0);for(let j=0;j<d;j++)if(bit(v,j))for(let k=0;k<6;k++)exp[k]^=cols[j][k];check(zero(xors(exp,ev(s,genWords[i])[0])),"parity equivariance");}}
 const stats={target:1,forbidden:badCount,reps:reps.length,equivariance:n*3};
 if(mode==="base")return stats;
 // Build normalized signatures as evaluations of the section-corrected generators
 // and of squares/commutators of the chosen lifts. This is the full dual of D x Gamma(U).
 function pack(a){let s="";for(let i=a.length-1;i>=0;i--)s+=(a[i]>>>0).toString(16).padStart(8,"0");return BigInt("0x"+s);}
 const nw=(n+31)>>>5,cols=Array.from({length:d},()=>new Uint32Array(nw));
 for(let i=0;i<n;i++)for(let j=0;j<d;j++)if(bit(images[i][0],j))cols[j][i>>>5]|=1<<(i&31);
 const colbig=cols.map(pack);
 function signature(h){let s=index[h],offset=new Uint32Array(nw),basis=chosen.map(i=>ev(s,genWords[i])),m=basis.map(([v])=>mask(v));for(let i=0;i<n;i++)if(ev(s,genWords[i])[1])offset[i>>>5]|=1<<(i&31);
 let z=pack(offset),q=new Uint32Array((d*(d+1)/2+31)>>>5),flip=(i)=>q[i>>>5]^=1<<(i&31);
 for(let i=0;i<d;i++){let [v,b]=basis[i];if(b)z^=colbig[i];if(dot(v,m[i]))flip(i);for(let j=0;j<i;j++){let uv=dot(basis[j][0],m[i]),vu=dot(v,m[j]);if(uv)z^=colbig[j]&colbig[i];if(uv^vu)flip(d+i*(i-1)/2+j);}}
 return z|(pack(q)<<BigInt(n));}
 let orbit=providedOrbit;
 if(!orbit){let piv=new Map(),visited=new Set();orbit=[];function insert(h){if(visited.has(h))return;visited.add(h);let x=signature(h);while(x){let p=x&-x;if(piv.has(p))x^=piv.get(p);else{piv.set(p,x);orbit.push(h);break;}}}insert(e);for(let h of orbit)for(let g of gens)insert(mul(h,g));stats.conjugations=visited.size;}
 stats.orbit=orbit;stats.orbitRank=orbit.length;check(orbit.length===66&&orbit[0]===e,"orbit rank");
 if(mode==="orbit")return stats;
 // Exact rank of the original parity frame, using a word-oriented uint32 echelon basis.
 const fw=frameText.trim().split(/\n/).map(JSON.parse),piv=Array(n).fill(null);let rank=0;
 if(mode==="rank-markowitz"){
  // Sparse exact row operations with a minimum-row-weight pivot and
  // a minimum-incidence column inside that row.
  const rows=[],inc=Array.from({length:n},()=>new Set()),buckets=Array.from({length:n+1},()=>new Set());
  let maxWeight=0,updates=0;
  for(let w of fw){check(Array.isArray(w)&&w.every(a=>Number.isInteger(a)&&a!==0&&Math.abs(a)<=3)&&bad(qs[end(w)]),"frame provenance");
   let row=new Set(),s=0;for(let k=0;k<4;k++)for(let a of w){let j=Math.abs(a)-1,u;if(a>0){u=3*s+j;s=right[u];}else{s=left[3*s+j];u=3*s+j;}let i=chord[u];if(i>=0){if(row.has(i))row.delete(i);else row.add(i);}}check(s===0&&row.size,"frame cycle");
   let i=rows.length;rows.push(row);buckets[row.size].add(i);for(let j of row)inc[j].add(i);
  }
  let low=1;
  while(rank<rows.length){while(low<=n&&!buckets[low].size)low++;check(low<=n,"zero residual rows");
   let i=buckets[low].values().next().value,row=rows[i],col=-1,degree=Infinity;for(let j of row)if(inc[j].size<degree){col=j;degree=inc[j].size;}
   maxWeight=Math.max(maxWeight,row.size);buckets[row.size].delete(i);for(let j of row)inc[j].delete(i);rows[i]=null;
   for(let k of inc[col]){let r=rows[k];buckets[r.size].delete(k);for(let j of row){if(r.has(j)){r.delete(j);inc[j].delete(k);}else{r.add(j);inc[j].add(k);}updates++;}check(r.size,"dependent frame");buckets[r.size].add(k);low=Math.min(low,r.size);}
   check(!inc[col].size,"pivot column");rank++;
  }check(rank===n-d&&fw.length===rank,"frame rank");Object.assign(stats,{frameRank:rank,maxWeight,updates,elapsedMs:Date.now()-startTime});return stats;
 }
 if(mode==="rank-sparse"){
  const piv=Array(n).fill(null);let steps=0,weight=0;
  for(let w of fw){check(Array.isArray(w)&&w.every(a=>Number.isInteger(a)&&a!==0&&Math.abs(a)<=3)&&bad(qs[end(w)]),"frame provenance");
   let row=new Uint32Array(nw),s=0,high=0;for(let k=0;k<4;k++)for(let a of w){let j=Math.abs(a)-1,u;if(a>0){u=3*s+j;s=right[u];}else{s=left[3*s+j];u=3*s+j;}let i=chord[u];if(i>=0){row[i>>>5]^=1<<(i&31);high=Math.max(high,i>>>5);}}check(s===0,"frame cycle");
   let inserted=false;for(let k=high;k>=0&&!inserted;k--)while(row[k]){let i=32*k+31-Math.clz32(row[k]),p=piv[i];if(!p){let a=[];for(let j=0;j<=k;j++)if(row[j])a.push(j,row[j]);piv[i]=Uint32Array.from(a);weight+=a.length/2;rank++;inserted=true;break;}steps++;for(let j=0;j<p.length;j+=2)row[p[j]]^=p[j+1];}check(inserted,"dependent frame");
  }check(rank===n-d&&fw.length===rank,"frame rank");Object.assign(stats,{frameRank:rank,steps,weight,elapsedMs:Date.now()-startTime});return stats;
 }
 if(mode==="rank-big"){
  const pow=Array.from({length:n},(_,i)=>1n<<BigInt(n-1-i)),piv=new Map();
  for(let w of fw){check(Array.isArray(w)&&w.every(a=>Number.isInteger(a)&&a!==0&&Math.abs(a)<=3)&&bad(qs[end(w)]),"frame provenance");
   let row=0n,s=0;for(let k=0;k<4;k++)for(let a of w){let j=Math.abs(a)-1,u;if(a>0){u=3*s+j;s=right[u];}else{s=left[3*s+j];u=3*s+j;}let i=chord[u];if(i>=0)row^=pow[i];}check(s===0,"frame cycle");
   while(row){let p=row&-row,prev=piv.get(p);if(prev===undefined){piv.set(p,row);rank++;break;}row^=prev;}check(row!==0n,"dependent frame");
  }check(rank===n-d&&fw.length===rank,"frame rank");stats.frameRank=rank;stats.elapsedMs=Date.now()-startTime;return stats;
 }
 if(!chunk)for(let w of fw){check(Array.isArray(w)&&w.every(a=>Number.isInteger(a)&&a!==0&&Math.abs(a)<=3)&&bad(qs[end(w)]),"frame provenance");
 let row=new Uint32Array(nw),s=0;for(let k=0;k<4;k++)for(let a of w){let j=Math.abs(a)-1,u;if(a>0){u=3*s+j;s=right[u];}else{s=left[3*s+j];u=3*s+j;}let i=chord[u];if(i>=0)row[i>>>5]^=1<<(i&31);}check(s===0,"frame cycle");let inserted=false;for(let k=nw-1;k>=0&&!inserted;k--)while(row[k]){let i=32*k+31-Math.clz32(row[k]);if(!piv[i]){piv[i]=row.slice(0,k+1);rank++;inserted=true;break;}let p=piv[i];for(let j=0;j<=k;j++)row[j]^=p[j];}check(inserted,"dependent frame");}
 if(!chunk){check(rank===n-d&&fw.length===rank,"frame rank");stats.frameRank=rank;}else check(fw.length===n-d,"frame count");
 if(mode==="rank")return stats;
 let frameChecks=0,constants=0,norms=0,pairs=0;
 for(let h of (chunk?orbit.slice(+chunk[1],+chunk[2]):orbit)){let s=index[h];for(let w of fw){let [v,z]=ev(s,w,4);check(zero(v)&&!z,"frame value");frameChecks++;}
 for(let q of reps){let t=words[index[q]],[v,z]=ev(s,t,4);check(zero(v)&&!z,"constant");constants++;
 let vals=[],masks=[];for(let i=0;i<d;i++){let r=genWords[chosen[i]],u=[],a=Array(6).fill(0),b=0;for(let k=0;k<4;k++){let p=Array(k).fill(t).flat(),[v,z]=ev(s,[...p,...r,...invWord(p)]);b^=z^dot(a,mask(v));a=xors(a,v);u.push(v);}check(zero(a)&&!b,"single");norms++;vals.push([xors(xors(u[1],u[2]),u[3]),xors(u[2],u[3]),u[3]]);masks.push([pmask(u[0]),pmask(u[1]),pmask(u[2])]);}
 for(let u of vals)for(let m of masks){check(!(dot(u[0],m[0])^dot(u[1],m[1])^dot(u[2],m[2])),"mixed");pairs++;}}}
 Object.assign(stats,{frameChecks,constants,norms,pairs,elapsedMs:Date.now()-startTime});return stats;
}
if(typeof require==='function'&&require.main===module){const fs=require('fs');console.log(JSON.stringify(audit(gunzip64(fs.readFileSync(process.argv[2]).toString('base64')),gunzip64(fs.readFileSync(process.argv[3]).toString('base64')),process.argv[4]||'full',process.argv[5]?JSON.parse(fs.readFileSync(process.argv[5],'utf8')):null)));}
