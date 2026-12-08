// Direct zero-parity character basis and packed all-pair replay, independent of the search.
const api=require('./agent03_power_certificates.js'),A=require('./agent03_crown93_adapter.js');
const C=(function coreModule(){
  const ok=(x,msg)=>{if(!x)throw Error(msg)};
  const bitlen=x=>{const h=x.toString(16);return 4*(h.length-1)+Math.floor(Math.log2(parseInt(h[0],16)))+1};
  function prepare(G,K,frameText){
    const n=G.n,d=K.d,L=G.gen.length;
    const chosen=Array(d).fill(-1);
    const pIndex=new Map(),pUnique=[],pIds=K.labels.map(a=>{
      const p=a[0];
      if(!pIndex.has(p)){pIndex.set(p,pUnique.length);pUnique.push(p)}
      return pIndex.get(p);
    });
    for(let j=0;j<n;j++){let p=K.labels[j][0];if(p&&!(p&(p-1n))){let i=bitlen(p)-1;if(chosen[i]<0)chosen[i]=j}}
    ok(chosen.every(j=>j>=0),"no parity basis lift");
    const pb=pUnique.map(p=>{let a=[];while(p){a.push(Number(p&255n));p>>=8n}return a});
    const right=Array.from({length:G.N},(_,v)=>G.gen.map(g=>G.mul(v,g)));
    const frame=frameText.trim().split(/\r?\n/).map(s=>{
      const w=JSON.parse(s);ok(G.bad(G.trace(w).q),"not forbidden frame word");
      const a=G.trace(w.concat(w,w,w));ok(a.q===0,"frame not closed");return a.out;
    });
    function translated(start){
      const left=Array.from({length:G.N},(_,v)=>G.mul(start,v));
      const labels=K.labels,coords=G.coord,p=Array(G.N),ip=Array(G.N);
      p[0]=K.one;ip[0]=K.one;
      for(const v of G.queue)for(let j=0;j<L;j++){
        if(coords[v*L+j]!==-1)continue;
        const u=right[v][j],i=coords[left[v]*L+j];
        p[u]=K.mul(p[v],i<0?K.one:labels[i]);ip[u]=K.inv(p[u]);
      }
      return G.chords.map(e=>{let v=Math.floor(e/L),j=e%L,u=right[v][j],i=coords[left[v]*L+j];return K.mul(K.mul(p[v],i<0?K.one:labels[i]),ip[u])});
    }
    function signature(images){
      const basis=chosen.map(j=>images[j]);
      // Evaluate the fixed ascending section of U in each translated map.
      const tabs=Array.from({length:Math.ceil(d/8)},(_,b)=>{
        let tab=Array(256);tab[0]=K.one;
        for(let x=1;x<256;x++){let low=x&-x,i=31-Math.clz32(low),j=b*8+i;tab[x]=j<d?K.mul(basis[j],tab[x^low]):tab[x^low]}
        return tab;
      });
      const sec=pb.map(bs=>{let a=K.one;for(let b=0;b<bs.length;b++)if(bs[b])a=K.mul(a,tabs[b][bs[b]]);return a});
      const words=new Uint32Array(Math.ceil((n+d*(d+1)/2)/32));
      const set=(i,b)=>{if(b)words[i>>>5]|=1<<(i&31)};
      for(let j=0;j<n;j++){
        const a=images[j],s=sec[pIds[j]];
        ok(a[0]===s[0],"parity projection is not equivariant");
        set(j,a[1]^s[1]);
      }
      let pos=n;
      for(let i=0;i<d;i++)set(pos++,K.parity(basis[i][0]&basis[i][2]));
      for(let i=0;i<d;i++){const mask=K.polarMask(basis[i][0]);for(let j=i+1;j<d;j++)set(pos++,K.parity(mask&basis[j][0]))}
      let hex="";for(let i=words.length-1;i>=0;i--)hex+=words[i].toString(16).padStart(8,"0");
      return BigInt("0x"+hex);
    }
    function frameCheck(images){
      const inv=images.map(K.inv);let count=0;
      for(const w of frame){
        let v=0n,z=0;
        for(const letter of w){const a=(letter>0?images:inv)[Math.abs(letter)-1];z^=a[1]^K.parity(v&a[2]);v^=a[0]}
        ok(v===0n&&z===0,"translated frame failure "+count);count++;
      }
      return count;
    }
    return {chosen,translated,signature,frameCheck,distinctParities:pUnique.length};
  }
  // Internal checkpointing is for splitting a trusted execution only.
  // The CLI below always starts from scratch; an arbitrary checkpoint
  // is not evidence that its earlier tests were performed.
  function orbitChunk(G,K,frameText,state=null,limit=Infinity,progress=()=>{}){
    const H=prepare(G,K,frameText),queue=state?state.queue.slice():[0],
      seen=new Set(queue),piv=new Map(state?state.piv.map(([i,s])=>[i,BigInt("0x"+s)]):[]),
      starts=state?state.starts.slice():[];
    let checked=state?state.checked:0,frameChecks=state?state.frameChecks:0;
    if(!state)for(const g of G.gen)H.signature(H.translated(g));
    const stop=checked+limit;
    for(;checked<queue.length&&checked<stop;){
      const h=queue[checked],images=H.translated(h);let s=H.signature(images);checked++;
      while(s){const i=bitlen(s)-1;if(piv.has(i))s^=piv.get(i);else{
        piv.set(i,s);starts.push(h);
        frameChecks+=H.frameCheck(images);
        for(const g of G.gen){const v=G.mul(h,g);if(!seen.has(v)){seen.add(v);queue.push(v)}}
        break;
      }}
      if(checked%10===0)progress({checked,rank:starts.length,pending:queue.length-checked,frameChecks});
    }
    ok(starts.length>0&&starts[0]===0,"root character missing");
    const O={starts,chosen:H.chosen,checked,frameChecks,distinctParities:H.distinctParities,complete:checked===queue.length};
    if(!O.complete)O.state={queue,piv:[...piv].map(([i,s])=>[i,s.toString(16)]),starts,checked,frameChecks};
    return O;
  }
  function orbit(G,K,frameText,progress=()=>{}){
    return orbitChunk(G,K,frameText,null,Infinity,progress);
  }
  function reps(G){
    const inv=G.gen.map(g=>{for(let h=0;h<G.N;h++)if(G.mul(g,h)===0)return h;throw Error("inverse")});
    const seen=new Uint8Array(G.N),out=[];
    for(let q=0;q<G.N;q++)if(G.bad(q)&&!seen[q]){
      out.push(q);seen[q]=1;const queue=[q];
      for(const x of queue)for(let i=0;i<G.gen.length;i++){
        const y=G.mul(G.mul(G.gen[i],x),inv[i]);ok(G.bad(y),"forbidden set not invariant");
        if(!seen[y]){seen[y]=1;queue.push(y)}
      }
    }
    return out;
  }
  function order(G,q){let v=q,k=1;while(v){v=G.mul(v,q);k++;ok(k<=4,"bad order")}return k}
  function checkReps(G,K,O,progress=()=>{},limit=Infinity,offset=0){
    ok(O.complete,"incomplete orbit");
    const chosen=O.chosen.map(j=>G.basis[j]),d=K.d,W=Math.ceil(d/32),repsQ=reps(G).filter(q=>q!==0);
    let singles=0,pairs=0,literalPairs=0,completed=0;
    const val=(word,start)=>K.evaluate(G.trace(word,start).out);
    const zero=a=>a[0]===0n&&a[1]===0;
    const parity32=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
    const write=(arr,off,v)=>{for(let i=0;i<W;i++){arr[off+i]=Number(v&0xffffffffn);v>>=32n}};
    for(const q of repsQ.slice(offset)){
      if(completed>=limit)break;
      const k=order(G,q),t=G.paths[q],L=k===2?W:3*W;
      for(const h of O.starts){
        const pos=[h];for(let i=1;i<k;i++)pos.push(G.mul(pos[i-1],q));
        const c=pos.map(v=>val(t,v));
        const P=a=>{let v=K.one;for(let i=0;i<k;i++)v=K.mul(K.mul(v,a[i]),c[i]);return k===2?K.mul(v,v):v};
        ok(zero(P(pos.map(()=>K.one))),`constant q=${q} h=${h}`);
        const values=new Uint32Array(d*L),masks=new Uint32Array(d*L);
        for(let i=0;i<d;i++){
          const a=pos.map(v=>val(chosen[i],v));ok(zero(P(a)),`single q=${q} h=${h} i=${i}`);singles++;
          if(k===2){const v=a[0][0]^a[1][0];write(values,i*L,v);write(masks,i*L,K.polarMask(v))}
          else{
            ok((a[0][0]^a[1][0]^a[2][0]^a[3][0])===0n,"nonzero norm parity");
            let suffix=a[3][0];
            for(let j=2;j>=0;j--){write(values,i*L+j*W,a[j][0]);write(masks,i*L+j*W,K.polarMask(suffix));suffix^=a[j][0]}
          }
        }
        // The defect is a polar pairing of the abelian components.
        // Packed 32-bit dot products check every ordered basis pair.
        for(let i=0;i<d;i++)for(let j=0;j<d;j++){
          let x=0,oi=i*L,oj=j*L;
          for(let z=0;z<L;z++)x^=masks[oi+z]&values[oj+z];
          if(parity32(x))throw Error(`mixed q=${q} h=${h} i=${i} j=${j}`);
          pairs++;
        }
        // Independent literal free-word control, not used as a substitute
        // for the exhaustive bilinear checks above.
        for(let z=0;z<4;z++){
          const i=(q+h+37*z)%d,j=(3*q+5*h+71*z)%d,w=chosen[i].concat(chosen[j],t);
          ok(zero(val(w.concat(w,w,w),h)),`literal pair q=${q} h=${h}`);literalPairs++;
        }
      }
      completed++;progress({q,k,completed,total:repsQ.length,singles,pairs,literalPairs});
    }
    return {offset,completed,total:repsQ.length,singles,pairs,literalPairs,complete:offset+completed===repsQ.length};
  }
  return {orbit,orbitChunk,checkReps,reps};
})();
if(require.main===module){
 const fs=require('fs'),zlib=require('zlib');
 const read=p=>{const b=fs.readFileSync(p);return (p.endsWith('.gz')?zlib.gunzipSync(b):b).toString('utf8')};
 const G=api.crown('93'),K=A.parseDual(read(process.argv[2]),G.n),frame=read(process.argv[3]);
 console.log(JSON.stringify(A.audit(G,K,frame)));
 const O=C.orbit(G,K,frame,x=>console.log(JSON.stringify(x)));console.log(JSON.stringify({rank:O.starts.length,checked:O.checked,frameChecks:O.frameChecks,distinctParities:O.distinctParities}));
 const r=C.checkReps(G,K,O,x=>console.log(JSON.stringify(x)));console.log(JSON.stringify(r));if(!r.complete)process.exitCode=1;
}
module.exports=C;
