// Agent 03 independent reference certificate checker. Node.js >= 18, no packages.
function certificateModule() {
"use strict";
const assert=(x,msg="invalid certificate")=>{if(!x)throw Error(msg)};
const invword=w=>w.slice().reverse().map(x=>-x);
const power=(w,k)=>Array.from({length:k},()=>w).flat();
const has=(v,i)=>((v>>BigInt(i))&1n)!==0n;
const top=v=>{if(!v)return -1;const h=v.toString(16);return 4*(h.length-1)+Math.floor(Math.log2(parseInt(h[0],16)))};
const parity=v=>{const n=top(v);for(let k=1;k<=n;k*=2)v^=v>>BigInt(k);return Number(v&1n)};
const hex=(s,b)=>{assert(typeof s==="string"&&/^[0-9a-f]+$/i.test(s),"hex vector");const v=BigInt("0x"+s);assert(v>>BigInt(b)===0n,"vector width");return v};
class Span {
 constructor(){this.p=new Map();this.origins=new Map()}
 reduce(v){while(v){const p=top(v);if(!this.p.has(p))return v;v^=this.p.get(p)}return 0n}
 add(v,origin){v=this.reduce(v);if(!v)return false;const p=top(v);this.p.set(p,v);if(origin!==undefined)this.origins.set(p,origin);return true}
 fullReduce(v){let r=0n;while(v){const p=top(v),row=this.p.get(p);if(row)v^=row;else{const b=1n<<BigInt(p);v^=b;r|=b}}return r}
 certificate(v,rows){
   const r=this.fullReduce(v);
   if(r){
     const j=top(r);let f=1n<<BigInt(j);
     for(const p of [...this.p.keys()].sort((a,b)=>a-b))if(parity(f&this.p.get(p)))f|=1n<<BigInt(p);
     assert(parity(f&v)===1&&rows.every(x=>parity(f&x)===0),"dual reconstruction");
     return {claim:"nonmember",functional:f.toString(16)};
   }
   const pending=new Set(),toggle=p=>{if(pending.has(p))pending.delete(p);else pending.add(p)};
   while(v){const p=top(v);assert(this.p.has(p),"missing target pivot");toggle(p);v^=this.p.get(p)}
   const use=[];
   // Reverse chronological order, not reverse pivot order: earlier pivots
   // are exactly the dependencies in the original insertion trace.
   for(const [p,i] of [...this.origins.entries()].reverse())if(pending.has(p)){
     pending.delete(p);use.push(i);let x=rows[i],z=this.p.get(p);
     while(x!==z){const q=top(x);assert(q>p&&this.origins.get(q)<i,"bad provenance");toggle(q);x^=this.p.get(q)}
   }
   assert(pending.size===0,"unexpanded provenance");
   return {claim:"member",use};
 }
 get rank(){return this.p.size}
}
function crown(){
 const fm=(a,b)=>{let r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&4)a^=7}return r};
 const mm=(a,b)=>[fm(a[0],b[0])^fm(a[1],b[2]),fm(a[0],b[1])^fm(a[1],b[3]),fm(a[2],b[0])^fm(a[3],b[2]),fm(a[2],b[1])^fm(a[3],b[3])];
 const I=[1,0,0,1],H=[I];for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++)if((fm(a,d)^fm(b,c))===1&&[a,b,c,d].join()!=I.join())H.push([a,b,c,d]);
 const idx=new Map(H.map((h,i)=>[h.join(),i]));assert(H.length===60);
 const M=H.map(a=>H.map(b=>idx.get(mm(a,b).join())));
 const act=H.map(([a,b,c,d])=>Array.from({length:256},(_,w)=>{const x=w&3,y=w>>2&3,z=w>>4&3,t=w>>6&3;return (fm(a,x)^fm(b,y))|((fm(c,x)^fm(d,y))<<2)|((fm(a,z)^fm(b,t))<<4)|((fm(c,z)^fm(d,t))<<6)}));
 const mul=(x,y)=>(M[x>>8][y>>8]<<8)|((x&255)^act[x>>8][y&255]);
 const inv=x=>{const h=M[x>>8].indexOf(0);return (h<<8)|act[h][x&255]};
 const order=x=>{let y=x,k=1;while(y){y=mul(y,x);k++;assert(k<=15360)}return k};
 let gen;outer:for(let a=1;a<60;a++)if(order(a<<8)===3)for(let b=1;b<60;b++)if(order(b<<8)===5){const q=[0],s=new Set(q);for(const v of q)for(const g of [a,b]){const w=M[v][g];if(!s.has(w)){s.add(w);q.push(w)}}if(q.length===60){gen=[a<<8,b<<8,65];break outer}}
 assert(gen,"marking");const good=x=>(x>>8)===0&&(fm(x&3,x>>6&3)^fm(x>>2&3,x>>4&3))!==0;
 return {N:15360,mul,inv,order,gen,good};
}
function cover(Q,normalized=false){
 const {N,mul,inv,gen}=Q, gi=gen.map(inv), E=3*N;
 const dst=Array.from({length:E},(_,e)=>mul(Math.floor(e/3),gen[e%3]));
 const removed=new Uint8Array(E);
 if(normalized)for(let k=0;k<2;k++){
   const seen=new Uint8Array(N),m=k===0?3:5;assert(Q.order(gen[k])===m);
   for(let q=0;q<N;q++)if(!seen[q]){let x=q;for(let j=0;j<m;j++){assert(!seen[x]);seen[x]=1;if(j===m-1)removed[3*x+k]=1;x=mul(x,gen[k])}assert(x===q)}
 }
 const parent=new Int32Array(N).fill(-1), via=new Int32Array(N), tree=new Uint8Array(E), queue=[0];parent[0]=0;
 for(const q of queue)for(const s of (normalized?[1,2,3,-1,-2,-3]:[1,2,3])){
   const k=Math.abs(s)-1, next=mul(q,s>0?gen[k]:gi[k]), e=3*(s>0?q:next)+k;
   if(!removed[e]&&parent[next]<0){parent[next]=q;via[next]=s;tree[e]=1;queue.push(next)}
 }
 assert(queue.length===N,"marking not onto");
 const coord=new Int32Array(E).fill(-1), edges=[];for(let e=0;e<E;e++)if(!removed[e]&&!tree[e]){coord[e]=edges.length;edges.push(e)}
 const path=q=>{const w=[];while(q){w.push(via[q]);q=parent[q]}return w.reverse()};
 const basis=i=>{assert(Number.isInteger(i)&&i>=0&&i<edges.length);const e=edges[i];return [...path(Math.floor(e/3)),e%3+1,...invword(path(dst[e]))]};
 function scan(w,emit=()=>{}){
   assert(Array.isArray(w),"word");let q=0;
   const edge=(e,sign)=>{assert(!removed[e]);if(coord[e]>=0)emit(coord[e],sign)};
   for(const s of w){assert(Number.isInteger(s)&&s!==0&&Math.abs(s)<=3,"signed generator");const k=Math.abs(s)-1,sign=s>0?1:-1, next=mul(q,sign>0?gen[k]:gi[k]),e=3*(sign>0?q:next)+k;
     if(!removed[e])edge(e,sign);
     else {const m=k===0?3:5;let z=q;for(let j=1;j<m;j++){const v=mul(z,sign>0?gi[k]:gen[k]);edge(3*(sign>0?v:z)+k,-sign);z=v}assert(z===next)}
     q=next;
   }return q;
 }
 const forbidden=w=>{const q=scan(w);assert(!Q.good(q)&&mul(mul(q,q),mul(q,q))===0,"not a forbidden base word")};
 return {Q,n:edges.length,edges,path,basis,scan,forbidden};
}
function reps(Q){
 const seen=new Uint8Array(Q.N),out=[];
 for(let q=1;q<Q.N;q++){if(seen[q]||Q.good(q))continue;const s=Q.mul(q,q);if(Q.mul(s,s)!==0)continue;
  out.push(q);const todo=[q];seen[q]=1;for(const x of todo)for(const g of Q.gen){const y=Q.mul(Q.mul(g,x),Q.inv(g));assert(!Q.good(y));if(!seen[y]){seen[y]=1;todo.push(y)}}
 }return out;
}
function qcollect(d,v,w){
 let z=v&w;for(let i=0;i<d;i++)if(has(w,i)&&i+1<d){
   const shift=d+i*(2*d-i-1)/2;
   z^=(v>>BigInt(i+1))<<BigInt(shift);
 }return z;
}
function binaryContext(C,cert){
 const n=C.n,d=cert.dimension;assert(Number.isInteger(d)&&d>=0&&d<=n,"dimension");
 assert(Array.isArray(cert.labels)&&cert.labels.length===n,"labels length");
 const labels=cert.labels.map(s=>hex(s,d)), image=new Span();labels.forEach(v=>image.add(v));assert(image.rank===d,"projection not onto");
 const qdim=d*(d+1)/2, mask=(1n<<BigInt(n))-1n, squares=labels.map(v=>qcollect(d,v,v));
 const evaluate=w=>{let a=0n,v=0n,z=0n;assert(C.scan(w,(i,s)=>{a^=1n<<BigInt(i);if(s<0)z^=squares[i];z^=qcollect(d,v,labels[i]);v^=labels[i]})===0,"word not in kernel");return {a,v,row:a|(z<<BigInt(n))}};
 const rel=w=>{C.forbidden(w);const r=evaluate(power(w,4));assert(r.v===0n,"forbidden row not in compression kernel");return r.row};
 assert(Array.isArray(cert.words),"words");const H=new Span(), D=new Span(), rows=[];
 for(const w of cert.words){const row=rel(w);H.add(row,rows.length);rows.push(row);D.add(row&mask)}
 assert(D.rank===n-d,"compression kernel lacks original relation provenance");
 const target=evaluate([3,3,3,3]);assert(target.a===0n&&target.v===0n,"target not central");
 return {d,n,qdim,labels,H,rows,rel,target:target.row};
}
// Reconstruct a proof word from an oriented closed Cayley path. A translated
// path is based at q, so conjugate its periodic blocks by an actual tree lift.
function decodePath(C,edges){
 assert(Array.isArray(edges)&&edges.length>0&&edges.length%4===0,"path length");
 const {Q}=C, {mul,gen}=Q;const letters=[];
 let q,start;
 for(const f of edges){
   assert(Number.isInteger(f)&&f!==0&&Math.abs(f)<=3*Q.N,"edge index");
   const e=Math.abs(f)-1,k=e%3,a=Math.floor(e/3),b=mul(a,gen[k]);
   const u=f>0?a:b,v=f>0?b:a;if(q===undefined)q=start=u;
   assert(q===u,"path discontinuity");q=v;letters.push(f>0?k+1:-k-1);
 }
 assert(q===start,"path not closed");
 const block=(a,b)=>{
   const len=(b-a)/4;if(!Number.isInteger(len)||len<1)return null;
   for(let i=a+len;i<b;i++)if(letters[i]!==letters[a+(i-a)%len])return null;
   const w=letters.slice(a,a+len),x=C.scan(w),y=mul(x,x);
   if(Q.good(x)||mul(y,y)!==0)return null;
   return w;
 };
 let blocks;const one=block(0,letters.length);
 if(one)blocks=[one];else for(let i=4;i<letters.length;i+=4){
   const a=block(0,i),b=block(i,letters.length);if(a&&b){blocks=[a,b];break}
 }
 assert(blocks,"path is not one or two forbidden fourth powers");
 const prefix=C.path(start);return blocks.map(w=>[...prefix,...w,...invword(prefix)]);
}
function read96Log(C,log){
 const lines=log.trim().split(/\r?\n/),header=lines.shift().trim().split(/\s+/);
 assert(header.length===3&&header[0]==="CROWN96"&&Number(header[1])===C.n,"log header");
 const dimension=Number(header[2]),labels=[],words=[];
 assert(lines.length>=C.n,"missing labels");
 for(let i=0;i<C.n;i++){const a=lines[i].trim().split(/\s+/);assert(a.length===2&&a[0]==="L","label record");labels.push(a[1])}
 for(let i=C.n;i<lines.length;i++){
   const a=lines[i].trim().split(/\s+/);assert(a.shift()==="R"&&a.length>0,"row record");words.push(...decodePath(C,a.map(Number)));
 }
 return {dimension,labels,words};
}
function assemble96(C,raw){
 const B=binaryContext(C,raw);
 const cert={...raw,...B.H.certificate(B.target,B.rows)};
 // A negative result is not emitted if the samples or closure are incomplete.
 // Independently re-run verification before returning any certificate.
 verify96(C,cert);
 return cert;
}
function verify96(C,cert){
 const B=binaryContext(C,cert),{d,n,qdim,labels,H,rows,rel,target}=B;
 if(cert.claim==="member"){
   assert(Array.isArray(cert.use),"membership indices");let sum=0n;for(const i of cert.use){assert(Number.isInteger(i)&&i>=0&&i<rows.length,"membership index");sum^=rows[i]}assert(sum===target,"incorrect derivation");
 }else if(cert.claim==="nonmember"){
   const f=hex(cert.functional,n+qdim);assert(parity(f&target)===1,"target not separated");for(const row of rows)assert(parity(f&row)===0,"functional fails on row");
   // A stable row span is checked using actual free-word conjugates, not a supplied action matrix.
   for(const w of cert.words)for(let g=1;g<=3;g++)assert(H.reduce(rel([g,...w,-g]))===0n,"span not conjugation stable");
   // Pick actual Schreier lifts of a basis of U.
   const img=new Span(), basis=[];for(let i=0;i<n;i++)if(img.add(labels[i]))basis.push(C.basis(i));assert(basis.length===d);
   for(const q of reps(C.Q)){const t=C.path(q);
     const check=w=>assert(H.reduce(rel(w))===0n,"missing forbidden sample");
     check(t);for(const r of basis){check([...r,...t]);for(const s of basis)check([...r,...s,...t])}
   }
 }else throw Error("unknown binary claim");
 return {claim:cert.claim,rank:H.rank,dimension:d};
}
function add4(m,i,x){const y=((m.get(i)||0)+x)%4;const z=(y+4)%4;if(z)m.set(i,z);else m.delete(i)}
function lambda(C,w){
 const n=C.n,a=new Map(),z=new Map();assert(C.scan(w,(i,s)=>{
   for(const [j,v] of a)if(j!==i){const l=Math.min(i,j),h=Math.max(i,j);const k=n+l*(2*n-l-1)/2+h-l-1;add4(z,k,j<i?v*s:-v*s)}
   add4(a,i,s);
 })===0,"word not in normalized kernel");for(const [i,v] of a)z.set(i,v);return z;
}
function verify74(C,cert){
 const n=C.n,width=n*(n+1)/2,target=lambda(C,[3,3,3,3]);
 const rel=w=>{C.forbidden(w);return lambda(C,power(w,4))};
 if(cert.claim==="member"){
   assert(Array.isArray(cert.terms));const sum=new Map(target);for(const item of cert.terms){assert(Number.isInteger(item.coefficient)&&item.coefficient>=0&&item.coefficient<4,"coefficient");for(const [i,v] of rel(item.word))add4(sum,i,-item.coefficient*v)}assert(sum.size===0,"incorrect mod4 derivation");
 }else if(cert.claim==="nonmember"){
   assert(Array.isArray(cert.functional));const f=new Map();for(const [i,c] of cert.functional){assert(Number.isSafeInteger(i)&&i>=0&&i<width&&!f.has(i)&&Number.isInteger(c)&&c>=1&&c<=3,"functional entry");f.set(i,c)}
   const dot=v=>{let a=0;for(const [i,x] of v)a=(a+x*(f.get(i)||0))%4;return a};
   assert(dot(target)!==0,"target not separated");
   // Deliberately exhaustive reference coverage, not a practical large-crown algorithm.
   const B=Array.from({length:n},(_,i)=>C.basis(i));
   for(let q=0;q<C.Q.N;q++){const s=C.Q.mul(q,q);if(C.Q.good(q)||C.Q.mul(s,s)!==0)continue;const t=C.path(q);
     const check=r=>assert(dot(rel([...r,...t]))===0,"functional fails on forbidden sample");
     check([]);for(let i=0;i<n;i++){const r=B[i];check(r);check([...r,...r]);for(let j=i+1;j<n;j++){const s=B[j];check([...r,...s]);check([...r,...s,...invword(r),...invword(s)])}}
   }
 }else throw Error("unknown mod4 claim");
 return {claim:cert.claim,dimension:n};
}
function selftest(){
 let linearCases=0;let state=1;const next=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state};
 for(let n=1;n<=12;n++)for(let trial=0;trial<100;trial++){
   const H=new Span(),rows=[];for(let i=0;i<n+3;i++){const x=BigInt(next()&((1<<n)-1));H.add(x,rows.length);rows.push(x)}
   const t=BigInt(next()&((1<<n)-1)),p=H.certificate(t,rows);
   if(p.claim==="member"){let z=0n;for(const i of p.use)z^=rows[i];assert(z===t,"provenance replay")}
   else{const f=BigInt("0x"+p.functional);assert(parity(f&t)===1&&rows.every(x=>parity(f&x)===0),"dual replay")}
   linearCases++;
 }
 // Exhaustive parity tests, independent bit-count oracle.
 for(let i=0;i<65536;i++){let p=0;for(let x=i;x;x>>=1)p^=x&1;assert(p===parity(BigInt(i)),"parity regression")}

 const Q={N:2,gen:[0,0,1],mul:(a,b)=>a^b,inv:a=>a,good:a=>a===1,order:a=>a?2:1};
 const C=cover(Q), n=C.n;assert(n===5);for(let i=0;i<n;i++){const m=[];assert(C.scan(C.basis(i),(j,s)=>m.push([j,s]))===0);assert(m.length===1&&m[0][0]===i&&m[0][1]===1)}
 // With no forbidden nonidentity element, all fourth powers of R vanish in the exponent-four model.
 const labels=Array.from({length:n},(_,i)=>(1n<<BigInt(i)).toString(16));
 const r=verify96(C,{claim:"nonmember",dimension:n,labels,words:[],functional:(1n<<BigInt(n+C.edges.indexOf(5))).toString(16)});
 assert(r.claim==="nonmember");
 let rejected=0;try{verify96(C,{claim:"member",dimension:n,labels,words:[],use:[]})}catch(e){rejected++}
 try{verify96(C,{claim:"nonmember",dimension:n-1,labels:labels.map((x,i)=>i===n-1?"0":x),words:[],functional:"1"})}catch(e){rejected++}
 try{verify96(C,{claim:"nonmember",dimension:n,labels,words:[[3]],functional:"1"})}catch(e){rejected++}
 assert(rejected===3,"negative tests");
 const t=lambda(C,[3,3,3,3]);const ti=[...t.keys()][0];assert(t.get(ti)===2);
 assert(verify74(C,{claim:"nonmember",functional:[[ti,1]]}).claim==="nonmember");
 const bad=cover({...Q,good:()=>false});
 assert(verify74(bad,{claim:"member",terms:[{word:[3],coefficient:1}]}).claim==="member");
 assert(verify96(bad,{claim:"member",dimension:n,labels,words:[[3]],use:[0]}).claim==="member");
 const mkpath=(q,w)=>{const out=[];for(const s of w){const k=Math.abs(s)-1,v=Q.mul(q,Q.gen[k]);out.push(s>0?3*q+k+1:-(3*v+k+1));q=v}return out};
 const paths=[mkpath(1,power([3],4)),mkpath(0,[...power([3],4),...power([-1],4)])];
 assert(decodePath(bad,paths[0]).length===1&&decodePath(bad,paths[1]).length===2,"path decoding");
 const log=["CROWN96 "+n+" "+n,...labels.map(x=>"L "+x),"R "+paths[0].join(" ")].join("\n");
 assert(assemble96(bad,read96Log(bad,log)).claim==="member","logged proof");
 assert(assemble96(C,{dimension:n,labels,words:[]}).claim==="nonmember","assembled dual");
 try{assemble96(bad,{dimension:n,labels,words:[]});throw Error("unexpected acceptance")}catch(e){assert(e.message==="missing forbidden sample","incomplete log regression");rejected++}
 try{verify96(bad,{claim:"nonmember",dimension:n,labels,words:[],functional:(1n<<BigInt(n+C.edges.indexOf(5))).toString(16)});throw Error("unexpected acceptance")}catch(e){assert(e.message==="missing forbidden sample","coverage regression");rejected++}
 try{verify74(bad,{claim:"nonmember",functional:[[ti,1]]});throw Error("unexpected acceptance")}catch(e){assert(e.message==="functional fails on forbidden sample","mod4 coverage regression");rejected++}

 for(let d=1;d<=5;d++)for(let a=0;a<(1<<d);a++)for(let b=0;b<(1<<d);b++){
   let z=BigInt(a&b),k=d;for(let i=0;i<d;i++)for(let j=i+1;j<d;j++,k++)if((a>>j&1)&&(b>>i&1))z|=1n<<BigInt(k);
   assert(z===qcollect(d,BigInt(a),BigInt(b)),"collector");
 }
 const Qc=crown(), free=cover(Qc), norm=cover(Qc,true);
 assert(free.n===30721&&norm.n===22529,"Schreier ranks");
 assert(reps(Qc).length>15);
 for(const k of [1,2])for(const c of [norm]){let letters=0;assert(c.scan(power([k],k===1?3:5),()=>letters++)===0);assert(letters===0,"torsion relation not collapsed")}
 for(const c of [free,norm])for(const i of [0,1,2,c.n-1]){const m=[];assert(c.scan(c.basis(i),(j,s)=>m.push([j,s]))===0);assert(m.length===1&&m[0][0]===i&&m[0][1]===1)}
 // Actual-crown regression: compare the raw signed Schreier word of a
 // translated Cayley path with the freely reduced reconstructed power(s).
 const ci=new Map(free.edges.map((e,i)=>[e,i])),freered=w=>{const a=[];for(const x of w){if(a.length&&a[a.length-1]===-x)a.pop();else a.push(x)}return a};
 const walk=(start,w)=>{let q=start;const edges=[];for(const s of w){const k=Math.abs(s)-1,v=Qc.mul(q,s>0?Qc.gen[k]:Qc.inv(Qc.gen[k]));edges.push(s>0?3*q+k+1:-(3*v+k+1));q=v}assert(q===start);return edges};
 let crownPaths=0,pairPaths=0;
 const checkPath=(start,w)=>{
   const path=walk(start,w),decoded=decodePath(free,path),left=[],right=[];
   for(const e of path){const i=ci.get(Math.abs(e)-1);if(i!==undefined)left.push(Math.sign(e)*(i+1))}
   for(const base of decoded)assert(free.scan(power(base,4),(i,s)=>right.push(s*(i+1)))===0);
   assert(freered(left).join()===freered(right).join(),"Schreier reconstruction mismatch");
 };
 let firstBad;
 for(let q=1;q<Qc.N;q++){
   const p=Qc.mul(q,q);if(Qc.good(q)||Qc.mul(p,p)!==0)continue;
   const w=free.path(q),start=(q*7919)%Qc.N;checkPath(start,power(w,4));crownPaths++;
   if(!firstBad)firstBad=w;
   if(pairPaths<256){checkPath(start,[...power(w,4),...power(invword(firstBad),4)]);pairPaths++}
 }
 return {toyRank:n, rejected, linearCases, parityCases:65536,crownPaths,pairPaths, crownMarking:Qc.gen, freeRank:free.n,normalizedRank:norm.n,forbiddenClasses:reps(Qc).length};
}
return {crown,cover,verify96,verify74,assemble96,read96Log,selftest};
}
const api=certificateModule();
if(process.argv[2]==='--self-test') console.log(JSON.stringify(api.selftest()));
else {
 const fs=require('fs'),mode=process.argv[2];
 if(mode==="assemble96"){const C=api.cover(api.crown()),raw=api.read96Log(C,fs.readFileSync(process.argv[3],"utf8"));const cert=api.assemble96(C,raw);fs.writeFileSync(process.argv[4],JSON.stringify(cert));console.log(JSON.stringify({claim:cert.claim,words:cert.words.length}));}
 else{if(!['74','96'].includes(mode))throw Error('usage: node file.js 74|96 certificate.json or assemble96 raw.log certificate.json');const cert=JSON.parse(fs.readFileSync(process.argv[3],'utf8')),C=api.cover(api.crown(),mode==='74');console.log(JSON.stringify(mode==='74'?api.verify74(C,cert):api.verify96(C,cert)));}
}
