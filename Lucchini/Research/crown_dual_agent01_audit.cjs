// Independent audit for #93 / #96. Native Node gzip is used for CLI replay.
function gunzip64(s){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/", lut=new Int16Array(128).fill(-1);for(let i=0;i<64;i++)lut[alphabet.charCodeAt(i)]=i;
 let b=new Uint8Array(Math.ceil(s.length*3/4)), n=0,v=0,k=0;for(const c of s){let x=lut[c.charCodeAt(0)];if(x===undefined||x<0)continue;v=(v<<6)|x;k+=6;if(k>=8){k-=8;b[n++]=(v>>k)&255}}
 if(b[0]!==31||b[1]!==139||b[2]!==8||b[3]!==0)throw Error("unexpected gzip header");
 let pos=80,out=new Uint8Array((b[n-4]|b[n-3]<<8|b[n-2]<<16|b[n-1]<<24)>>>0),p=0;
 function read(c){let a=0;for(let i=0;i<c;i++,pos++)a|=((b[pos>>3]>>(pos&7))&1)<<i;return a}
 function tree(l){let count=new Int32Array(16),next=new Int32Array(16),tab=new Map;for(let x of l)if(x)count[x]++;let c=0;for(let i=1;i<=15;i++){c=(c+count[i-1])*2;next[i]=c}for(let j=0;j<l.length;j++)if(l[j])tab.set((1<<l[j])|next[l[j]]++,j);return tab}
 function sym(t){let c=1;for(let i=1;i<=15;i++){c=c*2+read(1);if(t.has(c))return t.get(c)}throw Error("bad huffman")}
 const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 let last=0;while(!last){last=read(1);let type=read(2);if(type===0){pos=(pos+7)&~7;let len=read(16),neg=read(16);if((len^neg)!==65535)throw Error("bad stored length");for(let i=0;i<len;i++)out[p++]=read(8);continue}
 let lt,dt;if(type===1){lt=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));dt=tree(Array(32).fill(5))}else if(type===2){let a=read(5)+257,d=read(5)+1,c=read(4)+4,cl=Array(19).fill(0),order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];for(let i=0;i<c;i++)cl[order[i]]=read(3);let ct=tree(cl),ls=[];while(ls.length<a+d){let x=sym(ct);if(x<16)ls.push(x);else{let num=x===16?read(2)+3:x===17?read(3)+3:read(7)+11;let val=x===16?ls[ls.length-1]:0;while(num--)ls.push(val)}}lt=tree(ls.slice(0,a));dt=tree(ls.slice(a))}else throw Error("bad block");
 while(true){let x=sym(lt);if(x<256)out[p++]=x;else if(x===256)break;else{let len=lb[x-257]+read(le[x-257]),d=sym(dt),dist=db[d]+read(de[d]);for(let i=0;i<len;i++){out[p]=out[p-dist];p++}}}}
 if(p!==out.length)throw Error("gzip size mismatch");let crc=0xffffffff;for(const x of out){crc^=x;for(let j=0;j<8;j++)crc=(crc>>>1)^((crc&1)?0xedb88320:0)}if(((crc^0xffffffff)>>>0)!==((b[n-8]|b[n-7]<<8|b[n-6]<<16|b[n-5]<<24)>>>0))throw Error("gzip CRC mismatch");
 let chunks=[];for(let i=0;i<p;i+=32768)chunks.push(String.fromCharCode(...out.subarray(i,i+32768)));return chunks.join("");
}
function audit(dualText,frameText="",mode="root",starts=[]){
 const ck=(b,m)=>{if(!b)throw Error(m)};
 const parity=x=>{x^=x>>128n;x^=x>>64n;x^=x>>32n;let a=Number(x&0xffffffffn)>>>0;a^=a>>>16;a^=a>>>8;a^=a>>>4;return (0x6996>>>(a&15))&1};
 const bit=i=>1n<<BigInt(i), high=x=>{let s=x.toString(16);return (s.length-1)*4+31-Math.clz32(parseInt(s[0],16))};
 const bits=x=>{let a=[];let j=0;while(x){let w=Number(x&0xffffffffn)>>>0;while(w){let l=w&-w;a.push(j+31-Math.clz32(l));w=(w&(w-1))>>>0}j+=32;x>>=32n}return a};
 const pack=a=>{let s="";for(let i=a.length-1;i>=0;i--)s+=a[i].toString(16).padStart(8,"0");return BigInt("0x"+(s||"0"))};
 const lin=cols=>{let t=[];for(let k=0;k<cols.length;k+=8){let a=[0n];for(let j=0;j<8&&k+j<cols.length;j++){let m=a.length;for(let i=0;i<m;i++)a.push(a[i]^cols[k+j])}t.push(a)}return v=>{let r=0n;for(let i=0;v;i++,v>>=8n)r^=t[i][Number(v&255n)];return r}};
 const fm=(a,b)=>{let z=(b&1?a:0)^(b&2?a<<1:0);return z^(z&4?7:0)};
 const dec=x=>[x&3,x>>2&3,x>>4&3,x>>6&3], enc=a=>a[0]|a[1]<<2|a[2]<<4|a[3]<<6, det=x=>{let [a,b,c,d]=dec(x);return fm(a,d)^fm(b,c)};
 const mat=(a,b)=>[fm(a[0],b[0])^fm(a[1],b[2]),fm(a[0],b[1])^fm(a[1],b[3]),fm(a[2],b[0])^fm(a[3],b[2]),fm(a[2],b[1])^fm(a[3],b[3])];
 const H=Array.from({length:256},(_,i)=>i).filter(i=>det(i)===1), hi=new Int32Array(256).fill(-1);H.forEach((x,i)=>hi[x]=i);
 const hm=H.map(a=>H.map(b=>hi[enc(mat(dec(a),dec(b)))])),act=H.map(a=>Array.from({length:256},(_,b)=>{let [x,y,z,t]=dec(b),[p,q,r,s]=dec(a);return enc([fm(p,x)^fm(q,y),fm(r,x)^fm(s,y),fm(p,z)^fm(q,t),fm(r,z)^fm(s,t)])}));
 const id=hi[65]<<8, gs=[id|65,hi[84]<<8,hi[148]<<8], mul=(a,b)=>(hm[a>>8][b>>8]<<8)|((a&255)^act[a>>8][b&255]), N=15360;
 const bad=q=>{if((q>>8)===(id>>8)&&det(q&255))return 0;if(q===id)return 1;let s=mul(q,q);return s===id?2:mul(s,s)===id?4:0};
 const q=[id],ix=new Int32Array(N).fill(-1),parent=new Int32Array(N),pe=new Int32Array(N),R=new Int32Array(N*3),L=new Int32Array(N*3),tree=new Uint8Array(N*3),ws=[[]];ix[id]=0;for(let i=0;i<q.length;i++)for(let j=0;j<3;j++){let x=mul(q[i],gs[j]);if(ix[x]<0){ix[x]=q.length;q.push(x);parent[ix[x]]=i;pe[ix[x]]=3*i+j;tree[3*i+j]=1;ws.push([...ws[i],j+1])}R[3*i+j]=ix[x];L[3*ix[x]+j]=i}ck(q.length===N,"generation");
 const inv=w=>w.slice().reverse().map(x=>-x), walk=(start,w,visit)=>{let v=start;for(let a of w){let j=Math.abs(a)-1;if(a>0){visit(3*v+j,1);v=R[3*v+j]}else{v=L[3*v+j];visit(3*v+j,-1)}}return v};
 const rev=[],coord=new Int32Array(N*3).fill(-1);for(let e=0;e<N*3;e++)if(!tree[e]){coord[e]=rev.length;rev.push(e)}
 const lines=dualText.trim().split(/\r?\n/),[tag,ds,ns]=lines[0].split(/\s+/),d=+ds,n=+ns;ck(tag==="crown-central-dual-v1"&&d===173&&n===rev.length&&lines.length===n+d+2,"dual shape");
 const parse=a=>a.reduce((x,s,i)=>x|(BigInt("0x"+s)<<BigInt(64*i)),0n),sq=parse(lines[1].trim().split(/\s+/)),cross=lines.slice(2,d+2).map((l,i)=>{let x=parse(l.trim().split(/\s+/));ck(x<bit(i),"triangular");return x});
 ck(sq<bit(d),"square");let pol=cross.slice(),mc=Array.from({length:d},(_,i)=>sq&bit(i));for(let i=0;i<d;i++)for(let j of bits(cross[i])){pol[j]^=bit(i);mc[j]^=bit(i)}
 const mask=lin(mc),polar=lin(pol);
 const images=lines.slice(d+2).map(l=>{let [z,...a]=l.trim().split(/\s+/),v=parse(a);ck((z==="0"||z==="1")&&v<bit(d),"image");let m=mask(v);return [v,+z,m,parity(v&m)]});
 const zero=[0n,0,0n,0],edges=Array.from(coord,i=>i<0?zero:images[i]),chosen=Array(d).fill(-1);images.forEach(([v],i)=>{if(v&&!(v&(v-1n))&&chosen[high(v)]<0)chosen[high(v)]=i});ck(chosen.every(x=>x>=0),"retained basis");
 const evalword=(start,w,lab=edges)=>{let v=0n,z=0,m=0n;let end=walk(start,w,(e,s)=>{let [u,t,k,f]=lab[e];z^=t^parity(v&k)^(s<0?f:0);v^=u;m^=k});return [v,z,m,end]};
 const target=evalword(0,[1,1,1,1]);ck(target[0]===0n&&target[1]===1&&target[3]===0,"target");
 let counts={1:0,2:0,4:0},rep=[],seen=new Uint8Array(N),qi=new Int32Array(N);for(let i=0;i<N;i++){let j=walk(0,inv(ws[i]),()=>{});qi[q[i]]=q[j]}
 for(let a of q){let k=bad(a);if(!k)continue;counts[k]++;if(k===1||seen[a])continue;rep.push(a);for(let b of q)seen[mul(mul(b,a),qi[b])]=1}
 ck(counts[2]===315&&counts[4]===3600&&rep.length===21,"bad coverage");
 const rawAt=h=>{let hv=new Int32Array(N),tv=Array(N),tm=Array(N),tz=new Uint8Array(N);hv[0]=ix[h];tv[0]=0n;tm[0]=0n;for(let i=1;i<N;i++){let j=pe[i]%3,p=parent[i],e=3*hv[p]+j;hv[i]=R[e];let [v,z,m]=edges[e];tv[i]=tv[p]^v;tm[i]=tm[p]^m;tz[i]=tz[p]^z^parity(tv[p]&m)}return rev.map(e=>{let a=(e/3)|0,b=R[e],j=e%3,[v,z,m]=edges[3*hv[a]+j],u=tv[a]^v^tv[b],k=tm[a]^m^tm[b],t=tz[a]^z^tz[b]^parity(tv[a]&m)^parity(u&tm[b]);return [u,t,k,parity(u&k)]})};
 const basisWords=chosen.map(i=>{let e=rev[i],a=(e/3)|0;return [...ws[a],e%3+1,...inv(ws[R[e]])]});
 const base={N,n,d,counts,reps:rep.map(x=>[x,bad(x)]),target:[0,1],identity:id,marking:gs};
 if(mode==="geometry")return base;
 if(mode==="action"||mode==="full"){for(let h of gs){let raw=rawAt(h),map=lin(chosen.map(i=>raw[i][0]));for(let i=0;i<n;i++)ck(map(images[i][0])===raw[i][0],"parity not equivariant")}base.actionChecks=3*n;if(mode==="action")return base}
 let frameChords=[];
 if(["frame","batch","full"].includes(mode)){
 const frame=frameText.trim().split(/\r?\n/).map(JSON.parse);ck(frame.length===n-d,"frame count");let piv=Array(n).fill(0n);
 for(let w of frame){ck(w.every(a=>Number.isInteger(a)&&a&&Math.abs(a)<=3),"frame letter");let dest=walk(0,w,()=>{});ck(bad(q[dest])>0,"bad provenance");let row=0n,letters=[];let end=walk(0,[...w,...w,...w,...w],(e,s)=>{let i=coord[e];if(i>=0){letters.push(s*(i+1));if(mode!=="batch")row^=bit(i)}});ck(end===0,"frame loop");let v=0n;for(let a of letters)v^=images[Math.abs(a)-1][0];ck(v===0n,"frame parity");
 if(mode!=="batch"){while(row){let j=high(row);if(!piv[j]){piv[j]=row;break}row^=piv[j]}ck(row!==0n,"frame dependent")}frameChords.push(letters)}
 base.frameWords=frameChords.length;if(mode!=="batch")base.frameRank=frameChords.length;
 }
 const checkFrame=raw=>{for(let i=0;i<frameChords.length;i++){let v=0n,z=0;for(let a of frameChords[i]){let [u,t,m,f]=raw[Math.abs(a)-1];z^=t^parity(v&m)^(a<0?f:0);v^=u}ck(v===0n&&z===0,"frame rejected "+i)}};
 if(mode==="frame"){checkFrame(rawAt(id));return {...base,frameRoot:true}}
 let queue=[id],visited=new Set([id]);
 if(mode==="orbit"||mode==="full"){
 const colarr=Array.from({length:d},()=>new Uint32Array(Math.ceil(n/32)));for(let i=0;i<n;i++)for(let j of bits(images[i][0]))colarr[j][i>>>5]|=1<<(i&31);
 const cols=colarr.map(pack),inter=Array.from({length:d},(_,i)=>Array.from({length:i},(_,j)=>cols[i]&cols[j]));
 const signature=raw=>{let offsets=new Uint32Array(Math.ceil(n/32)),diag=0n,pr=new Uint32Array(Math.ceil(d*(d-1)/64));raw.forEach((a,i)=>{if(a[1])offsets[i>>>5]|=1<<(i&31)});let off=pack(offsets),bb=chosen.map(i=>raw[i]);for(let i=0;i<d;i++){let [v,z,m,f]=bb[i];if(z)off^=cols[i];if(f)diag|=bit(i);for(let j=0;j<i;j++){let [u,,k]=bb[j],uv=parity(u&m),vu=parity(v&k);if(uv)off^=inter[i][j];if(uv^vu){let t=i*(i-1)/2+j;pr[t>>>5]|=1<<(t&31)}}}return off|(diag<<BigInt(n))|(pack(pr)<<BigInt(n+d))};
 let piv=new Map;queue=[];visited=new Set;
 function insert(h){if(visited.has(h))return;visited.add(h);let s=signature(rawAt(h));while(s){let i=high(s);if(!piv.has(i)){piv.set(i,s);queue.push(h);return}s^=piv.get(i)}}
 insert(id);for(let i=0;i<queue.length;i++)for(let g of gs)insert(mul(queue[i],g));ck(queue.length===66,"orbit rank "+queue.length);base.orbitRank=queue.length;base.conjugations=visited.size;base.orbit=queue;if(mode==="orbit")return base;
 }
 if(mode==="batch"){ck(starts.length>0&&starts.every(x=>Number.isInteger(x)&&x>=0&&x<N),"invalid starts");queue=starts}
 let stats={frames:0,constants:0,norms:0,mixed:0};
 if(mode==="batch"||mode==="full")for(let h of queue){checkFrame(rawAt(h));stats.frames+=frameChords.length}
 // Directly replay forbidden coset constants, individual norms and every ordered mixed defect.
 for(let a of rep){let t=ws[ix[a]],powers=[[],t,[...t,...t],[...t,...t,...t]],conj=powers.map(p=>basisWords.map(w=>[...p,...w,...inv(p)]));for(let h of queue){let start=ix[h],c=evalword(start,[...t,...t,...t,...t]);ck(c[0]===0n&&c[1]===0&&c[3]===start,"constant");stats.constants++;
 let V=[],M=[];for(let i=0;i<d;i++){let v=0n,z=0,vs=[],ms=[];for(let k=0;k<4;k++){let [u,y,m,end]=evalword(start,conj[k][i]);ck(end===start,"conjugate loop");z^=y^parity(v&m);v^=u;vs.push(u);ms.push(polar(u))}ck(v===0n&&z===0,"norm "+a+" "+h+" "+i);V.push([vs[1]^vs[2]^vs[3],vs[2]^vs[3],vs[3]]);M.push(ms);stats.norms++}
 for(let i=0;i<d;i++)for(let j=0;j<d;j++){let u=V[i],v=M[j];ck(parity((u[0]&v[0])^(u[1]&v[1])^(u[2]&v[2]))===0,"mixed "+a+" "+h+" "+i+" "+j);stats.mixed++}
 }}return {...base,starts:queue,...stats,mode};
}
if(typeof module!=='undefined'){module.exports={audit,gunzip64};if(require.main===module){const fs=require('node:fs'),zlib=require('node:zlib');const read=p=>{if(!p||p==='-')return '';const b=fs.readFileSync(p);return (p.endsWith('.gz')?zlib.gunzipSync(b):b).toString('utf8')};console.log(JSON.stringify(audit(read(process.argv[2]),read(process.argv[3]),process.argv[4]||'full',process.argv.slice(5).map(Number)),null,2));}}
