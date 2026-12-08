// Independent bit-packed replay of PR #93's published dual file.
const api = require('./agent03_power_certificates.js');
const A = (function adapterModule(api){
  const ok=(b,msg)=>{if(!b)throw Error(msg||"invalid dual certificate")};
  const p16=new Uint8Array(65536);for(let i=1;i<65536;i++)p16[i]=p16[i>>1]^(i&1);
  const parity=x=>{x^=x>>128n;x^=x>>64n;x^=x>>32n;x^=x>>16n;return p16[Number(x&65535n)]};
  const bitlen=x=>{if(!x)return 0;const h=x.toString(16);return 4*(h.length-1)+Math.floor(Math.log2(parseInt(h[0],16)))+1};
  function parseDual(text,n){
    const lines=text.trim().split(/\r?\n/),header=lines[0].trim().split(/\s+/);
    const d=Number(header[1]);ok(header.length===3&&header[0]==="crown-central-dual-v1"&&Number(header[2])===n&&Number.isInteger(d)&&d>0&&d<=256,"dual header");
    ok(lines.length===n+d+2,"dual line count");
    const decode=ws=>ws.reduce((v,w,i)=>{ok(/^[0-9a-fA-F]{1,16}$/.test(w),"invalid hex");return v|(BigInt("0x"+w)<<BigInt(64*i))},0n);
    const square=decode(lines[1].trim().split(/\s+/));
    const cross=lines.slice(2,d+2).map(s=>decode(s.trim().split(/\s+/)));
    ok(bitlen(square)<=d&&cross.every((v,i)=>bitlen(v)<=i),"invalid bilinear form");
    const col=Array.from({length:d},(_,j)=>{let x=(square>>BigInt(j)&1n)<<BigInt(j);for(let i=j+1;i<d;i++)if(cross[i]>>BigInt(j)&1n)x|=1n<<BigInt(i);return x});
    const table=columns=>Array.from({length:Math.ceil(d/8)},(_,j)=>Array.from({length:256},(_,k)=>{let v=0n;for(let i=0;i<8;i++)if(k>>i&1&&j*8+i<d)v^=columns[j*8+i];return v}));
    const evalTable=(tab,v)=>{let x=0n,i=0;while(v){x^=tab[i++][Number(v&255n)];v>>=8n}return x};
    const tab=table(col),polarTab=table(col.map((c,i)=>c^cross[i]^((square>>BigInt(i)&1n)<<BigInt(i))));
    const mask=v=>evalTable(tab,v),polarMask=v=>evalTable(polarTab,v);
    const make=(v,z)=>[v,z,mask(v)];
    const labels=lines.slice(d+2).map(s=>{const [z,...words]=s.trim().split(/\s+/),v=decode(words);ok((z==="0"||z==="1")&&bitlen(v)<=d,"invalid label");return make(v,Number(z))});
    const one=[0n,0,0n],mul=(a,b)=>[a[0]^b[0],a[1]^b[1]^parity(a[0]&b[2]),a[2]^b[2]],inv=a=>[a[0],a[1]^parity(a[0]&a[2]),a[2]];
    const inverseLabels=labels.map(inv);
    const evaluate=w=>{let v=0n,z=0,m=0n;for(const a of w){const b=(a>0?labels:inverseLabels)[Math.abs(a)-1];ok(b,"invalid chord");z^=b[1]^parity(v&b[2]);v^=b[0];m^=b[2]}return [v,z,m]};
    return {d,one,make,mul,inv,evaluate,labels,polarMask,parity};
  }
  const zero=a=>a[0]===0n&&a[1]===0,pow4=w=>w.concat(w,w,w);
  function audit(G,K,frameText,rankCheck=true){
    const target=G.trace(pow4([G.target]));ok(target.q===0&&K.evaluate(target.out)[1]===1&&K.evaluate(target.out)[0]===0n,"target not separated");
    let constants=0,frame=0,rank=0;
    for(let q=0;q<G.N;q++)if(G.bad(q)){
      const w=G.trace(pow4(G.paths[q]));ok(w.q===0&&zero(K.evaluate(w.out)),`constant fails ${q}`);constants++;
    }
    const piv=Array(G.n).fill(0n);
    for(const line of frameText.trim().split(/\r?\n/)){
      const w=JSON.parse(line),start=0;
      ok(Number.isInteger(start)&&start>=0&&start<G.N,"invalid start");
      ok(G.bad(G.trace(w).q),"not a genuine forbidden power");
      const t=G.trace(pow4(w),start);ok(t.q===start&&zero(K.evaluate(t.out)),`frame fails ${frame}`);
      if(rankCheck){let p=0n;for(const a of t.out)p^=1n<<BigInt(Math.abs(a)-1);while(p){const i=bitlen(p)-1;if(piv[i])p^=piv[i];else{piv[i]=p;rank++;break}}}
      frame++;
    }
    if(rankCheck)ok(frame===rank&&rank===G.n-K.d,"frame does not independently span the discarded parity space");
    return {target:"(0,1)",constants,frame,rank:rankCheck?rank:null};
  }
  function order(G,q){let v=q,k=1;while(v){v=G.mul(v,q);k++;ok(k<=4)}return k}
  function fiber(G,K,q){
    ok(G.bad(q),"not forbidden");const k=order(G,q);
    if(k===1)return {q,k,generators:0,pairs:0,accepted:true,reason:"kernel exponent four"};
    const pos=[0];for(let i=1;i<k;i++)pos.push(G.mul(pos[i-1],q));
    const val=(w,v)=>K.evaluate(G.trace(w,v).out),c=pos.map(v=>val(G.paths[q],v));
    const P=h=>{let a=K.one;for(let i=0;i<k;i++)a=K.mul(K.mul(a,h[i]),c[i]);if(k===2)a=K.mul(a,a);return a};
    const base=P(pos.map(()=>K.one));if(!zero(base))return {q,k,accepted:false,reason:"constant"};
    const piv=Array(k*K.d).fill(0n),dm=(1n<<BigInt(K.d))-1n;
    function insert(x){while(x){const i=bitlen(x)-1;if(piv[i])x^=piv[i];else{piv[i]=x;return}}}
    const translated=pos.map(start=>{
      const paths=Array(G.N);paths[0]=K.one;
      for(const v of G.queue)for(let j=0;j<G.gen.length;j++){
        const e=v*G.gen.length+j,u=G.mul(v,G.gen[j]);
        if(G.coord[e]!==-1)continue;
        const i=G.coord[G.mul(start,v)*G.gen.length+j];
        paths[u]=K.mul(paths[v],i<0?K.one:K.labels[i]);
      }
      return {start,paths,inv:paths.map(K.inv)};
    });
    let generators=0;
    for(const edge of G.chords){
      const v=Math.floor(edge/G.gen.length),j=edge%G.gen.length,u=G.mul(v,G.gen[j]);
      const h=translated.map(({start,paths,inv})=>{const i=G.coord[G.mul(start,v)*G.gen.length+j];return K.mul(K.mul(paths[v],i<0?K.one:K.labels[i]),inv[u])});
      if(!zero(P(h)))return {q,k,accepted:false,reason:"generator",generators};
      let p=0n;for(let i=0;i<k;i++)p|=h[i][0]<<BigInt(i*K.d);insert(p);generators++;
    }
    const rows=piv.filter(x=>x!==0n).map(v=>pos.map((_,i)=>K.make(v>>BigInt(i*K.d)&dm,0)));
    const values=rows.map(P);let pairs=0;
    for(let i=0;i<rows.length;i++)for(let j=0;j<rows.length;j++){
      const h=rows[i].map((a,k)=>K.mul(a,rows[j][k]));
      if(P(h)[1]^values[i][1]^values[j][1]^base[1])return {q,k,accepted:false,reason:"bilinear defect",generators,pairs};pairs++;
    }
    return {q,k,accepted:true,generators,pairs,spanRank:rows.length};
  }
  return {parseDual,audit,fiber,order};
})(api);
if(require.main===module){
  const fs=require('fs'), zlib=require('zlib');
  const read=p=>{const b=fs.readFileSync(p);return (p.endsWith('.gz')?zlib.gunzipSync(b):b).toString('utf8')};
  const G=api.crown('93'),K=A.parseDual(read(process.argv[2]),G.n);
  console.log(JSON.stringify(A.audit(G,K,read(process.argv[3]))));
  if(process.argv[4]==='--all-fibers'){
    let count=0;for(let q=0;q<G.N;q++)if(G.bad(q)){const r=A.fiber(G,K,q);if(!r.accepted)throw Error(JSON.stringify(r));count++;if(count%100===0)console.log('fibers '+count)}
    console.log('COMPLETE INDEPENDENT ALL-FIBER SEPARATOR VERIFIED '+count);
  }else for(const v of process.argv.slice(4)){const r=A.fiber(G,K,Number(v));console.log(JSON.stringify(r));if(!r.accepted)process.exitCode=1;}
}
module.exports=A;
