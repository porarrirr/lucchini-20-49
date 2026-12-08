// Replays an exported #149 wreath certificate; no closure/extractor dependencies.
"use strict";
// Byte-for-byte input agreement with the independent CROWN38 exporter.
function decodeCrown38(bytes, q, centralBits=35) {
  const ok=(x,m)=>{if(!x)throw Error("CROWN38 "+m);};
  const magic=[67,82,79,87,78,51,56,0], k=3+centralBits;
  const words=3+q.linearCodes.length+3+64+(3+k)*q.n;
  ok(bytes.length===8+8*words,"length");
  ok(magic.every((v,i)=>bytes[i]===v),"header");
  const view=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength);
  let i=8;
  function read() {
    const v=view.getBigUint64(i,true);i+=8;
    ok(v<=BigInt(Number.MAX_SAFE_INTEGER),"integer range");
    return Number(v);
  }
  ok(read()===q.n&&read()===3&&read()===centralBits,"dimensions");
  for(const m of q.linearCodes)ok(read()===m,"linear factor ordering");
  for(const g of q.gens)ok(read()===g,"quotient marking");
  function matrix(rows,cols,bits) {
    return Array.from({length:rows},()=>Array.from({length:cols},()=>{
      const value=read();ok(value<2**bits,"coordinate range");return value;
    }));
  }
  const coc=matrix(8,8,centralBits),lifts=matrix(3,q.n,k),phi=matrix(k,q.n,k);
  ok(i===bytes.length,"trailing bytes");
  return {coc,lifts,phi};
}

function replay(data, quotient, centralBits=35) {
  const {n,gens,mul,inv,rel,bad}=quotient;
  const k=3+centralBits;
  const ok=(x,m)=>{if(!x)throw Error(m);};
  const range=n=>Array.from({length:n},(_,i)=>i);
  const vector=(v,length,bits,label)=>{
    ok(Array.isArray(v)&&v.length===length,label+" length");
    return BigUint64Array.from(v,(x)=>{
      ok(Number.isSafeInteger(x)&&x>=0&&x<2**bits,label+" coordinate");
      return BigInt(x);
    });
  };
  const matrix=(a,m,len,bits,label)=>{
    ok(Array.isArray(a)&&a.length===m,label+" count");
    return a.map((v,i)=>vector(v,len,bits,label+" "+i));
  };
  const coc=matrix(data.coc,8,8,centralBits,"coc");
  const basis=matrix(data.phi,k,n,k,"phi");
  const lifts=matrix(data.lifts,3,n,k,"lifts").map((f,i)=>({g:gens[i],f}));
  for(let a=0;a<8;a++)ok(coc[a][0]===0n&&coc[0][a]===0n,"coc normalization");
  for(let a=0;a<8;a++) {
    for(let b=0;b<8;b++)for(let c=0;c<8;c++)
      ok((coc[a][b]^coc[a^b][c])===(coc[b][c]^coc[a][b^c]),"coc associativity");
  }
  const km=(a,b)=>(a^b)^(coc[Number(a&7n)][Number(b&7n)]<<3n);
  const ki=a=>a^(coc[Number(a&7n)][Number(a&7n)]<<3n);
  const sq=a=>km(a,a);
  const comm=(a,b)=>km(km(ki(a),ki(b)),km(a,b));
  const bits=range(k).map(i=>1n<<BigInt(i));
  const zero=new BigUint64Array(n);
  const W1={g:0,f:zero};
  function wm(a,b) {
    const f=new BigUint64Array(n);
    for(let q=0;q<n;q++) f[q]=km(a.f[mul(b.g,q)],b.f[q]);
    return {g:mul(a.g,b.g),f};
  }
  function wi(a) {
    const g=inv(a.g),f=new BigUint64Array(n);
    for(let q=0;q<n;q++)f[q]=ki(a.f[mul(g,q)]);
    return {g,f};
  }
  const is1=a=>a.g===0&&a.f.every(v=>v===0n);
  function wt(a,p) {
    let g=0;
    for(let i=0;i<p;i++)g=mul(a.g,g);
    if(g!==0)return false;
    for(let x=0;x<n;x++){
      let f=0n,q=x;
      for(let i=0;i<p;i++){f=km(a.f[q],f);q=mul(a.g,q);}
      if(f!==0n)return false;
    }
    return true;
  }
  for(let b=0;b<k;b++)ok(basis[b][0]===bits[b],"phi identity coordinate");
  for(let q=0;q<n;q++)for(let b=3;b<k;b++)
    ok((basis[b][q]&7n)===0n,"central phi image");
  const low=range(8).map(()=>new BigUint64Array(n));
  for(let q=0;q<n;q++)for(let a=0;a<8;a++){
    let z=0n, at0=0n;
    for(let i=0;i<3;i++)if(a>>i&1){z=km(z,basis[i][q]);at0=km(at0,bits[i]);}
    ok(at0===BigInt(a),"low coordinate normal form");
    low[a][q]=z;
  }
  function phiAt(a,q) {
    let r=low[Number(a&7n)][q];
    for(let i=3;i<k;i++)if(a&bits[i])r^=basis[i][q];
    return r;
  }
  const inS=a=>a.g===0&&a.f.every((v,q)=>v===phiAt(a.f[0],q));
  for(let q=0;q<n;q++)for(let i=0;i<3;i++){
    ok(sq(basis[i][q])===phiAt(sq(bits[i]),q),"phi square");
    for(let j=i+1;j<3;j++)
      ok(comm(basis[i][q],basis[j][q])===phiAt(comm(bits[i],bits[j]),q),"phi commutator");
  }
  for(const L of lifts)for(let b=0;b<k;b++){
    const q0=inv(L.g),v=L.f[q0];
    const c=km(km(v,basis[b][q0]),ki(v));
    for(let q=0;q<n;q++)ok(km(L.f[q],basis[b][q])===km(phiAt(c,mul(L.g,q)),L.f[q]),
      "normalization "+L.g+"/"+b+"/"+q);
  }
  const signed=lifts.concat(lifts.map(wi));
  const evalWord=w=>w.reduce((a,i)=>wm(a,signed[i>0?i-1:2-i]),W1);
  for(const r of rel)ok(inS(evalWord(r)),"relator membership");
  const pred=Array(n).fill(null), qq=[0];pred[0]=[0,0];
  for(let i=0;i<qq.length;i++)for(let s=0;s<3;s++){
    const v=mul(qq[i],gens[s]);
    if(pred[v]===null){pred[v]=[qq[i],s+1];qq.push(v);}
  }
  ok(qq.length===n,"marked quotient does not generate");
  function word(q) {
    const path=[];
    while(q){path.push(pred[q][1]);q=pred[q][0];}
    return path.reverse();
  }
  const S=basis.map(f=>({g:0,f}));
  let badPowers=0;
  for(const q of bad){
    const t=evalWord(word(q));
    const check=w=>{ok(wt(w,4),"bad fourth power: "+q+"/"+badPowers);badPowers++;};
    ok(t.g===q,"bad representative word");
    check(t);
    for(const u of S)check(wm(u,t));
    for(let i=0;i<3;i++)for(let j=0;j<3;j++)check(wm(S[i],wm(S[j],t)));
  }
  ok(!wt(lifts[2],4)&&wt(lifts[2],8),"order-eight witness");
  return {qOrder:n,centralBits,cocTriples:512,phiSquares:3*n,phiCommutators:3*n,
    normalization:3*k*n,relators:rel.length,badPowers,orderEight:true};
}
function selfTest() {
  const q={n:4,gens:[1,0,2],linearCodes:[9,23,18,77],mul:(a,b)=>a^b,inv:x=>x,rel:[[1,1],[2],[3,3],[1,3,-1,-3]],bad:[1]};
  const data={
    // D8 x C2 with r=e0, reflection=e1, and conjugation lift alpha(r)=r, alpha(s)=rs.
    coc:Array.from({length:8},(_,a)=>Array.from({length:8},(_,b)=>((a&1)^((a>>1)&1))&(b&1))),
    phi:[[1,1,1,1],[2,2,11,11],[4,4,4,4],[8,8,8,8]],
    lifts:[[0,0,0,0],[0,0,0,0],[0,0,1,1]],
  };
  const pass=replay(data,q,1);
  const reject=(modify,m)=>{
    const d=JSON.parse(JSON.stringify(data)), Q={...q};modify(d,Q);
    let err;
    try{replay(d,Q,1);}catch(e){err=e.message;}
    if(!err?.includes(m))throw Error("expected "+m+", got "+err);
  };
  reject(d=>d.coc[0][1]=1,"normalization");
  reject(d=>d.phi[0][1]=2,"square");
  reject(d=>d.lifts[2]=[0,0,0,0],"normalization");
  reject((d,Q)=>Q.bad=[2],"bad fourth power");
  // Model the exporter's uint64-le framing without depending on Node Buffer.
  const words=[q.n,3,1,...q.linearCodes,...q.gens,...data.coc.flat(),...data.lifts.flat(),...data.phi.flat()];
  const bytes=new Uint8Array(8+8*words.length);
  bytes.set([67,82,79,87,78,51,56,0]);
  const view=new DataView(bytes.buffer);
  words.forEach((x,i)=>view.setBigUint64(8+8*i,BigInt(x),true));
  const binary=replay(decodeCrown38(bytes,q,1),q,1);
  if(JSON.stringify(pass)!==JSON.stringify(binary))throw Error("binary replay mismatch");
  function rejectBytes(b,m) {
    let err;
    try{decodeCrown38(b,q,1);}catch(e){err=e.message;}
    if(!err?.includes(m))throw Error("expected binary "+m+", got "+err);
  }
  rejectBytes(bytes.subarray(0,bytes.length-1),"length");
  const reordered=bytes.slice();reordered[8+3*8]^=1;
  rejectBytes(reordered,"linear factor ordering");
  const wrongMark=bytes.slice();wrongMark[8+(3+q.linearCodes.length)*8]^=1;
  rejectBytes(wrongMark,"quotient marking");
  return {selfTest:pass,nonabelian:true,binaryReplay:true,negativeControls:7};
}
if(typeof module!=="undefined"){
  module.exports={replay,selfTest,decodeCrown38};
  if(require.main===module){
    if(process.argv[2]==="--self-test")console.log(JSON.stringify(selfTest()));
    else{
      if(process.argv.length!==3)throw Error("usage: node g0_wreath_certificate_replay.js FILE.bin|FILE.json");
      const raw=require("node:fs").readFileSync(process.argv[2]);
      const q=require("./g0_wreath_presentation_audit.js").buildQ();
      const data=process.argv[2].endsWith(".json")?JSON.parse(raw.toString("utf8")):decodeCrown38(raw,q);
      console.log(JSON.stringify(replay(data,q)));
    }
  }
}
