// Agent 03 independent reference certificate checker. Node.js >= 18, no packages.
function certificateModule() {
"use strict";
const assert=(x,msg="invalid certificate")=>{if(!x)throw Error(msg)};
const invword=w=>w.slice().reverse().map(x=>-x);
const power=(w,k)=>Array.from({length:k},()=>w).flat();
const has=(v,i)=>((v>>BigInt(i))&1n)!==0n;
const top=v=>v.toString(2).length-1;
const parity=v=>{let p=0;while(v){v&=v-1n;p^=1}return p};
const hex=(s,b)=>{assert(typeof s==="string"&&/^[0-9a-f]+$/i.test(s),"hex vector");const v=BigInt("0x"+s);assert(v>>BigInt(b)===0n,"vector width");return v};
class Span {
 constructor(){this.p=new Map()}
 reduce(v){while(v){const p=top(v);if(!this.p.has(p))return v;v^=this.p.get(p)}return 0n}
 add(v){v=this.reduce(v);if(!v)return false;this.p.set(top(v),v);return true}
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
 for(const w of cert.words){const row=rel(w);rows.push(row);H.add(row);D.add(row&mask)}
 assert(D.rank===n-d,"compression kernel lacks original relation provenance");
 const target=evaluate([3,3,3,3]);assert(target.a===0n&&target.v===0n,"target not central");
 return {d,n,qdim,labels,H,rows,rel,target:target.row};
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
 return {toyRank:n, rejected, crownMarking:Qc.gen, freeRank:free.n,normalizedRank:norm.n,forbiddenClasses:reps(Qc).length};
}
return {crown,cover,verify96,verify74,selftest};
}
const api=certificateModule();
if(process.argv[2]==='--self-test') console.log(JSON.stringify(api.selftest()));
else {const cert=JSON.parse(require('fs').readFileSync(process.argv[3],'utf8')); const mode=process.argv[2]; if(!['74','96'].includes(mode))throw Error('usage: node file.js 74|96 certificate.json'); const C=api.cover(api.crown(),mode==='74'); console.log(JSON.stringify(mode==='74'?api.verify74(C,cert):api.verify96(C,cert)));}
