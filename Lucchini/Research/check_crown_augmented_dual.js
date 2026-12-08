/* Independent exact dual certificate replay for #96 / #93.
 * All arithmetic is binary, using unsigned 32-bit words. No external packages.
 * Node: node this-file.js sample.dual.gz
 * The exported function accepts the uncompressed strings, so the same
 * implementation can also run in a restricted JavaScript environment.
 */
"use strict";
function verify(dualText, frameText, report=console.log, mode="signature-all", suppliedOrbit=null) {
  const check=(v,msg)=>{if(!v)throw Error(msg)};
  const t0=Date.now(), say=(s)=>report(s+" ("+((Date.now()-t0)/1000).toFixed(2)+" s)");
  const det=(w)=>fm(w&3,w>>>6)^fm(w>>>2&3,w>>>4&3);
  function fm(a,b){let z=(b&1?a:0)^(b&2?a<<1:0);return z^(z&4?7:0)}
  function matmul(a,b){
    let x=a&3,y=a>>>2&3,z=a>>>4&3,t=a>>>6;
    let u=b&3,v=b>>>2&3,w=b>>>4&3,r=b>>>6;
    return (fm(x,u)^fm(y,w))|((fm(x,v)^fm(y,r))<<2)|
      ((fm(z,u)^fm(t,w))<<4)|((fm(z,v)^fm(t,r))<<6);
  }
  const H=[],hi=new Int32Array(256).fill(-1);
  for(let a=0;a<256;a++)if(det(a)===1){hi[a]=H.length;H.push(a)}
  check(H.length===60,"SL2 size");
  const hm=new Uint8Array(3600),act=new Uint8Array(60*256);
  for(let h=0;h<60;h++){
    for(let k=0;k<60;k++){const r=hi[matmul(H[h],H[k])];check(r>=0,"SL2 closure");hm[h*60+k]=r}
    for(let w=0;w<256;w++){
      const a=H[h],x=a&3,y=a>>>2&3,z=a>>>4&3,t=a>>>6;
      const u=w&3,v=w>>>2&3,b=w>>>4&3,c=w>>>6;
      act[h*256+w]=(fm(x,u)^fm(y,v))|((fm(z,u)^fm(t,v))<<2)|
         ((fm(x,b)^fm(y,c))<<4)|((fm(z,b)^fm(t,c))<<6);
    }
  }
  const N=15360,E=N*3,e=hi[65]*256,gens=[e|65,hi[84]*256,hi[148]*256];
  const mul=(a,b)=>(hm[(a>>>8)*60+(b>>>8)]<<8)|((a&255)^act[(a>>>8)*256+(b&255)]);
  const invs=new Int32Array(N);
  for(let h=0;h<60;h++){let k=0;while(hm[h*60+k]!==e>>>8)k++;
    for(let w=0;w<256;w++)invs[h*256+w]=k*256+act[k*256+w]}
  const q=[e],idx=new Int32Array(N).fill(-1),right=new Int32Array(E),left=new Int32Array(E),
    parent=new Int32Array(N),treeEdge=new Int32Array(N).fill(-1),tree=new Uint8Array(E),paths=[[]];
  idx[e]=0;
  for(let i=0;i<q.length;i++)for(let j=0;j<3;j++){
    let v=mul(q[i],gens[j]);if(idx[v]<0){idx[v]=q.length;q.push(v);
      parent[idx[v]]=i;treeEdge[idx[v]]=i*3+j;tree[i*3+j]=1;paths.push([...paths[i],j+1])}
    right[i*3+j]=idx[v];left[idx[v]*3+j]=i;
  }
  check(q.length===N,"marking not onto");
  const chords=[],ci=new Int32Array(E).fill(-1);
  for(let i=0;i<E;i++)if(!tree[i]){ci[i]=chords.length;chords.push(i)}
  const n=chords.length;check(n===30721,"Schreier rank");
  const inverse=w=>w.slice().reverse().map(x=>-x);
  const basisWord=i=>{const a=chords[i];return [...paths[a/3|0],a%3+1,...inverse(paths[right[a]])]};
  function walk(start,w,reps=1,emit=null){let v=start;
    for(let k=0;k<reps;k++)for(const a of w){const j=Math.abs(a)-1;check(j>=0&&j<3&&Number.isInteger(a),"bad letter");
      if(a>0){if(emit)emit(v*3+j,1);v=right[v*3+j]}
      else{v=left[v*3+j];if(emit)emit(v*3+j,-1)}}return v;
  }
  function orderBad(a){if(a===e)return 1;
    if((a>>>8)===(e>>>8)&&det(a&255))return 0;
    const b=mul(a,a);return b===e?2:mul(b,b)===e?4:0}
  const reps=[],seen=new Uint8Array(N);let bad2=0,bad4=0;
  for(const a of q){const o=orderBad(a);if(o===2)bad2++;if(o===4)bad4++;
    if(o<2||seen[a])continue;reps.push(a);
    for(const h of q)seen[mul(mul(h,a),invs[h])]=1;
  }
  check(bad2===315&&bad4===3600&&reps.length===21,"forbidden coverage");
  say("CROWN: "+bad2+" forbidden involutions, "+bad4+" forbidden order-four elements; "+reps.length+" classes");
  // No appeal to a subgroup classification for the odd-prime obstruction.
  const id=e>>>8,hmul=(a,b)=>hm[a*60+b],horder=a=>{let u=a,k=1;while(u!==id){u=hmul(u,a);k++;check(k<=60,"bad H order")}return k};
  const h3=[],h5=[];
  for(let i=0;i<60;i++){const o=horder(i);if(o===3)h3.push(i);if(o===5)h5.push(i)}
  let oddPairs=0;
  for(const a of h3)for(const b of h5){const got=new Uint8Array(60),todo=[id];got[id]=1;
    for(let i=0;i<todo.length;i++)for(const g of [a,b]){const y=hmul(todo[i],g);if(!got[y]){got[y]=1;todo.push(y)}}
    check(todo.length===60,"proper subgroup with both odd primes");oddPairs++;
  }
  const sq4=x=>fm(x,x),coc=h=>{const a=H[h];return sq4(fm(a&3,a>>>2&3))|(sq4(fm(a>>>4&3,a>>>6))<<2)};
  let cocChecks=0;
  for(let h=0;h<60;h++)for(let k=0;k<60;k++){
    check(coc(hmul(h,k))===(coc(h)^act[h*256+coc(k)]),"cocycle identity");cocChecks++;
  }
  let noninner=true;
  for(let v=0;v<16;v++)if(H.every((_,h)=>coc(h)===(v^act[h*256+v])))noninner=false;
  check(noninner,"cocycle is inner");
  const orbitV=new Set(H.map((_,h)=>act[h*256+1]));
  check(orbitV.size===15&&!orbitV.has(0),"natural module not transitive");
  const fixed=[];for(let v=0;v<16;v++)if(H.every((_,h)=>act[h*256+1]!==1||act[h*256+v]===v))fixed.push(v);
  check(fixed.length===4&&fixed.every(v=>v<4),"stabilizer fixed space");
  say("CROWN OBSTRUCTION: "+oddPairs+" odd-order pairs, "+cocChecks+" cocycle identities; noninner and natural-module checks pass");

  const lines=dualText.trim().split(/\r?\n/),head=lines[0].trim().split(/\s+/),d=Number(head[1]),W=Math.ceil(d/32),S=2*W+2,Z=2*W,J=Z+1;
  check(head[0]==="crown-central-dual-v1"&&d===173&&Number(head[2])===n&&lines.length===n+d+2,"dual format");
  function vec(fields){
    check(fields.length===Math.ceil(d/64),"wrong vector length");let v=new Uint32Array(W);
    for(let i=0;i<fields.length;i++){check(/^[0-9a-fA-F]{1,16}$/.test(fields[i]),"bad hex");
      const k=BigInt("0x"+fields[i]);v[2*i]=Number(k&0xffffffffn);
      if(2*i+1<W)v[2*i+1]=Number(k>>32n);else check(k>>32n===0n,"overflow")}
    check((d%32===0||v[W-1]>>> (d%32)===0),"padding bits");return v;
  }
  const sq=vec(lines[1].trim().split(/\s+/)),cross=[];
  for(let i=0;i<d;i++){
    const a=vec(lines[2+i].trim().split(/\s+/));
    for(let j=i;j<d;j++)check(!((a[j>>>5]>>>(j&31))&1),"not lower triangular");cross.push(a);
  }
  function parity(x){x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1}
  function dot(a,ai,b,bi){let x=0;for(let k=0;k<W;k++)x^=a[ai+k]&b[bi+k];return parity(x)}
  function mask(dst,di){for(let k=0;k<W;k++)dst[di+W+k]=dst[di+k]&sq[k];
    for(let i=0;i<d;i++)if(dot(dst,di,cross[i],0))dst[di+W+(i>>>5)]^=1<<(i&31);
    dst[di+J]=dot(dst,di,dst,di+W);}
  const image=new Uint32Array(n*S),edge=new Uint32Array(E*S),chosen=new Int32Array(d).fill(-1);
  for(let i=0;i<n;i++){
    let [z,...fields]=lines[d+2+i].trim().split(/\s+/);check(z==="0"||z==="1","bad scalar");
    const v=vec(fields),p=i*S;image.set(v,p);image[p+Z]=Number(z);mask(image,p);
    edge.set(image.subarray(p,p+S),chords[i]*S);
    let one=-1;for(let j=0;j<W;j++)if(v[j]){if(one>=0||(v[j]&(v[j]-1))!==0){one=-2;break}one=j*32+31-Math.clz32(v[j])}
    if(one>=0&&chosen[one]<0)chosen[one]=i;
  }
  check(chosen.every(i=>i>=0),"parity not onto");
  const basis=Array.from(chosen,basisWord);
  function product(dst,di,a,ai,b,bi,invert=false){
    const z=a[ai+Z]^b[bi+Z]^(invert?b[bi+J]:0)^dot(a,ai,b,bi+W);
    for(let k=0;k<2*W;k++)dst[di+k]=a[ai+k]^b[bi+k];
    dst[di+Z]=z;dst[di+J]=dot(dst,di,dst,di+W);
  }
  function zero(a,ai,includeZ=true){for(let k=0;k<W;k++)if(a[ai+k])return false;return !includeZ||a[ai+Z]===0}
  function rawImages(h){
    const tr=new Int32Array(N),pot=new Uint32Array(N*S),out=new Uint32Array(n*S),tmp=new Uint32Array(S);
    for(let v=0;v<N;v++)tr[v]=idx[mul(h,q[v])];
    for(let v=1;v<N;v++){const p=parent[v],a=treeEdge[v];product(pot,v*S,pot,p*S,edge,(tr[p]*3+a%3)*S)}
    for(let i=0;i<n;i++){const a=chords[i],v=a/3|0,u=right[a];product(tmp,0,pot,v*S,edge,(tr[v]*3+a%3)*S);
      product(out,i*S,tmp,0,pot,u*S,true)}
    return out;
  }
  function evPath(h,w,reps=1,closed=false){let v=idx[h],ans=new Uint32Array(S);
    for(let k=0;k<reps;k++)for(const a of w){let j=Math.abs(a)-1,ed;
      if(a>0){ed=v*3+j;v=right[ed]}else{v=left[v*3+j];ed=v*3+j}
      product(ans,0,ans,0,edge,ed*S,a<0);
    }if(closed)check(v===idx[h],"free word not closed");return ans}
  const evFree=(h,w,reps=1)=>evPath(h,w,reps,true);
  const target=evFree(e,[1],4);check(zero(target,0,false)&&target[Z]===1,"target not separated");
  // Cross-check the potential-based raw images against literal signed words.
  for(const h of [e,...gens]){const raw=rawImages(h);
    for(let i=0;i<n;i+=97){const r=evFree(h,basisWord(i));
      for(let j=0;j<S;j++)check(r[j]===raw[i*S+j],"potential/word disagreement")}}
  say("TARGET: good fourth power maps to (0,1); path-potential controls passed");

  function parityAction(h){
    const raw=rawImages(h),cols=Array.from(chosen,i=>raw.subarray(i*S,i*S+W));
    const blocks=Math.ceil(d/8),table=new Uint32Array(blocks*256*W);
    for(let b=0;b<blocks;b++)for(let v=1;v<256;v++){
      const bit=31-Math.clz32(v&-v),k=b*8+bit,p=(b*256+v)*W,r=(b*256+(v&(v-1)))*W;
      for(let j=0;j<W;j++)table[p+j]=table[r+j]^(k<d?cols[k][j]:0)}
    const result=new Uint32Array(W);
    for(let i=0;i<n;i++){result.fill(0);const a=i*S;
      for(let b=0;b<blocks;b++){const v=image[a+(b>>>2)]>>>((b&3)*8)&255,p=(b*256+v)*W;
        for(let j=0;j<W;j++)result[j]^=table[p+j]}
      for(let j=0;j<W;j++)check(result[j]===raw[a+j],"parity equivariance failure");
    }
    // Invertibility follows from the finite-order free conjugation action,
    // but also check full rank on the retained columns explicitly.
    let pp=new Array(d),rank=0;
    for(const c of cols){let v=c.slice();for(let k=d-1;k>=0;k--)if((v[k>>>5]>>>(k&31))&1){
      if(pp[k]){for(let j=0;j<W;j++)v[j]^=pp[k][j]}else{pp[k]=v;rank++;break}}}
    check(rank===d,"singular action");
  }
  for(const h of gens)parityAction(h);
  say("PARITY ACTION: "+(3*n)+" original generators checked");

  if(mode==="preflight")return {n,d,bad2,bad4,reps};
  function echelon(size){
    const words=Math.ceil(size/32),piv=new Array(size),row=new Uint32Array(words);let rank=0;
    function add(a,high){
      for(let k=high;k>=0;k--)while(a[k]){
        const p=k*32+31-Math.clz32(a[k]),r=piv[p];
        if(!r){let sparse=[];for(let j=0;j<=k;j++)if(a[j])sparse.push(j,a[j]);
          piv[p]=sparse.length<k+1?{s:Uint32Array.from(sparse)}:{d:a.slice(0,k+1)};
          rank++;return true}
        if(r.s){const s=r.s;for(let j=0;j<s.length;j+=2)a[s[j]]^=s[j+1]}
        else{const z=r.d;for(let j=0;j<z.length;j++)a[j]^=z[j]}
      }return false;
    }
    return {row,add,get rank(){return rank}};
  }

  function frameData(rankCheck=true){
    const words=frameText.trim().split(/\r?\n/),rows=[],el=echelon(n);
    check(words.length===n-d,"frame count");
    for(let i=0;i<words.length;i++){
      const w=JSON.parse(words[i]);check(Array.isArray(w)&&w.length>0,"bad frame word");
      const v=walk(0,w);check(orderBad(q[v])>0,"nonforbidden frame word");
      let row=[],hi=0;el.row.fill(0);
      check(walk(0,w,4,(ed,sign)=>{const a=ci[ed];if(a>=0){row.push(sign*(a+1));el.row[a>>>5]^=1<<(a&31);hi=Math.max(hi,a>>>5)}})===0,"frame word not closed");
      if(rankCheck)check(el.add(el.row,hi),"dependent frame row "+i);
      rows.push(Int32Array.from(row));
    }
    if(rankCheck){check(el.rank===n-d,"frame rank");say("FRAME RANK: "+el.rank+" independent genuine fourth powers");}return rows;
  }
  function frameCheck(raw,rows){
    const v=new Uint32Array(W);
    for(let i=0;i<rows.length;i++){v.fill(0);let z=0;
      for(const a of rows[i]){const p=(Math.abs(a)-1)*S;
        z^=raw[p+Z]^(a<0?raw[p+J]:0)^dot(v,0,raw,p+W);
        for(let k=0;k<W;k++)v[k]^=raw[p+k]}
      check(z===0&&v.every(x=>x===0),"frame failure at "+i);
    }
  }
  function form(raw){const m=d*(d+1)/2,r=new Uint32Array(Math.ceil(m/32));
    function set(k){r[k>>>5]|=1<<(k&31)}
    for(let i=0;i<d;i++){const a=chosen[i]*S;if(raw[a+J])set(i);
      for(let j=0;j<i;j++){const b=chosen[j]*S;
        if(dot(raw,a,raw,b+W)^dot(raw,b,raw,a+W))set(d+i*(i-1)/2+j)}}
    return r;
  }
  function orbitCheck(rows){
    const el=echelon(d*(d+1)/2),orbit=[],visited=new Set();
    function add(h){if(visited.has(h))return;visited.add(h);
      const raw=rawImages(h);frameCheck(raw,rows);
      const r=form(raw);if(el.add(r,r.length-1))orbit.push(h)}
    add(e);for(let i=0;i<orbit.length;i++){
      for(const g of gens)add(mul(orbit[i],g));
      if((i+1)%10===0)say("ORBIT: "+(i+1)+" expanded, "+orbit.length+" rank, "+visited.size+" frame replays");
    }
    check(orbit.length>0,"zero orbit");
    say("ORBIT COMPLETE: "+orbit.length+" rank, "+visited.size+" checked conjugations; "+(rows.length*visited.size)+" frame checks");
    return orbit;
  }

  // Alternative exact frame-free criterion. Compute the scalar restriction
  // of each conjugated map to D x Gamma(U), with normalized offsets.
  // A row on the whole space is determined by its quadratic form and the
  // values on generator i after removing its canonical retained word.
  const toBig=a=>BigInt("0x"+Array.from(a).reverse().map(x=>x.toString(16).padStart(8,"0")).join(""));
  function signatureOrbit(){
    const m=d*(d+1)/2,cols=Array.from({length:d},()=>new Uint32Array(Math.ceil(n/32)));
    for(let i=0;i<n;i++)for(let j=0;j<W;j++){
      let a=image[i*S+j];while(a){const b=31-Math.clz32(a&-a);cols[j*32+b][i>>>5]|=1<<(i&31);a=(a&(a-1))>>>0}
    }
    const col=cols.map(toBig),piv=new Map(),fpiv=new Map(),orbit=[],visited=new Set();
    function ins(p,x){while(x){let k=x.toString(16).length-1;
      // Highest set bit within the leading hex digit.
      const l=x.toString(16);k=4*k+31-Math.clz32(parseInt(l[0],16));
      if(p.has(k))x^=p.get(k);else{p.set(k,x);return true}}
      return false}
    function signature(h){
      const raw=rawImages(h),off=new Uint32Array(Math.ceil(n/32));
      for(let i=0;i<n;i++)if(raw[i*S+Z])off[i>>>5]|=1<<(i&31);
      let z=toBig(off);
      for(let i=0;i<d;i++){const a=chosen[i]*S;
        if(raw[a+Z])z^=col[i];
        for(let j=0;j<i;j++){const b=chosen[j]*S;
          if(dot(raw,b,raw,a+W))z^=col[j]&col[i];}
      }
      const f=toBig(form(raw));
      return [f|(z<<BigInt(m)),f];
    }
    function add(h){if(visited.has(h))return;visited.add(h);
      const [s,f]=signature(h),b=ins(piv,s),c=ins(fpiv,f);
      if(b)orbit.push(h);
      check(!c||b,"quadratic projection cannot gain rank without full signature");
    }
    add(e);for(let i=0;i<orbit.length;i++){
      for(const g of gens)add(mul(orbit[i],g));
      if((i+1)%10===0)say("SIGNATURE ORBIT "+(i+1)+" expanded; rank "+piv.size+" / "+fpiv.size);
    }
    check(piv.size===fpiv.size,"core parity kernel contains extra directions");
    say("SIGNATURE ORBIT COMPLETE: "+piv.size+" full and quadratic rank; "+visited.size+" checked conjugations");
    return orbit;
  }
  function fibers(orbit,from=0,to=reps.length){
    let constants=0,norms=0,pairs=0;
    const polar=new Uint32Array(d*W);
    // Symmetric polarization of c: the diagonal cancels.
    for(let i=0;i<d;i++)for(let j=0;j<i;j++)if((cross[i][j>>>5]>>>(j&31))&1){
      polar[i*W+(j>>>5)]^=1<<(j&31);polar[j*W+(i>>>5)]^=1<<(i&31)}
    const blocks=Math.ceil(d/8),pt=new Uint32Array(blocks*256*W);
    for(let b=0;b<blocks;b++)for(let v=1;v<256;v++){
      const bit=31-Math.clz32(v&-v),k=b*8+bit,p=(b*256+v)*W,r=(b*256+(v&(v-1)))*W;
      for(let j=0;j<W;j++)pt[p+j]=pt[r+j]^(k<d?polar[k*W+j]:0);
    }
    function polarMask(v,out,oi){
      for(let b=0;b<blocks;b++){const x=v[b>>>2]>>>((b&3)*8)&255,p=(b*256+x)*W;
        for(let j=0;j<W;j++)out[oi+j]^=pt[p+j]}
    }
    // Check all ordered pairs at once: transpose the second argument,
    // then use a four-bit lookup table for exact GF(2) matrix products.
    function mixedPacked(suff,masks){
      const width=3*W,bits=32*width,blocks=bits/4;
      const tr=new Uint32Array(bits*W),tab=new Uint32Array(blocks*16*W),out=new Uint32Array(W);
      for(let j=0;j<d;j++)for(let k=0;k<width;k++){
        let x=masks[j*width+k];while(x){const b=31-Math.clz32(x&-x);
          tr[(k*32+b)*W+(j>>>5)]|=1<<(j&31);x=(x&(x-1))>>>0}
      }
      for(let b=0;b<blocks;b++)for(let v=1;v<16;v++){
        const k=b*4+31-Math.clz32(v&-v),p=(b*16+v)*W,r=(b*16+(v&(v-1)))*W;
        for(let j=0;j<W;j++)tab[p+j]=tab[r+j]^tr[k*W+j];
      }
      for(let i=0;i<d;i++){
        out.fill(0);
        for(let b=0;b<blocks;b++){const v=suff[i*width+(b>>>3)]>>>((b&7)*4)&15;
          if(v){const p=(b*16+v)*W;for(let j=0;j<W;j++)out[j]^=tab[p+j]}}
        check(out.every(x=>x===0),"forbidden mixed packed row "+i);
      }
    }
    for(const a of reps.slice(from,to)){const t=paths[idx[a]],powers=[e,a,mul(a,a),mul(mul(a,a),a)];
      for(const h of orbit){
        const constval=evFree(h,t,4);check(zero(constval,0),"forbidden constant");constants++;
        const suff=new Uint32Array(d*3*W),masks=new Uint32Array(d*3*W);
        // Translate the inner loop, but keep the conjugation by the prefix.
        // At a nonroot start the prefix need not have trivial scalar image.
        const prefixes=powers.map((p,k)=>evPath(h,t,k));
        for(let i=0;i<d;i++){const seq=powers.map(p=>evFree(mul(h,p),basis[i])),norm=new Uint32Array(S);
          for(let k=0;k<4;k++){const v=seq[k],p=prefixes[k];
            v[Z]^=dot(p,0,v,W)^dot(v,0,p,W);
            if(i===0){const pre=Array.from({length:k},()=>t).flat(),direct=evFree(h,[...pre,...basis[i],...inverse(pre)]);
              for(let j=0;j<S;j++)check(direct[j]===v[j],"conjugation prefix disagreement");}
            product(norm,0,norm,0,v,0);
          }
          check(zero(norm,0),"forbidden single "+a+" "+h+" "+i);norms++;
          for(let k=0;k<3;k++){
            const pos=(i*3+k)*W;polarMask(seq[k],masks,pos);
            for(let l=k+1;l<4;l++)for(let j=0;j<W;j++)suff[pos+j]^=seq[l][j];
          }
        }
        mixedPacked(suff,masks);
        // Independent direct dot-product regression on the identity map.
        if(h===e)for(let i=0;i<d;i++)for(let j=0;j<d;j++){
          let x=0,p=i*3*W,r=j*3*W;for(let k=0;k<3*W;k++)x^=suff[p+k]&masks[r+k];
          check(parity(x)===0,"forbidden mixed direct "+a+" "+i+" "+j);
        }
        pairs+=d*d;
      }
      say("FIBER "+a+": "+constants+" constants, "+norms+" singles, "+pairs+" ordered mixed checks");
    }
    say((from===0&&to===reps.length?"ALL FIBERS PASS: ":"FIBER BLOCK PASS ["+from+","+to+"): ")+constants+" constants, "+norms+" singles, "+pairs+" mixed checks");
    return {constants,norms,pairs};
  }
  if(mode==="fibers"){const [orbit,from,to]=suppliedOrbit;check(Array.isArray(orbit)&&orbit[0]===e&&Number.isInteger(from)&&Number.isInteger(to)&&0<=from&&from<to&&to<=reps.length,"bad orbit or range");return fibers(orbit,from,to)}
  if(mode==="rank"){frameData();return {rank:n-d};}
  if(mode==="signature"){return signatureOrbit();}
  if(mode==="signature-all"){const orbit=signatureOrbit();return {orbit,...fibers(orbit)};}
  const rows=frameData(mode!=="orbit-unchecked-rank"),orbit=orbitCheck(rows);
  if(mode==="orbit"||mode==="orbit-unchecked-rank")return orbit;
  return {orbit,...fibers(orbit)};
}
if(typeof module!=="undefined")module.exports=verify;
if(typeof require!=="undefined"&&require.main===module){
  const fs=require("node:fs"),zlib=require("node:zlib");
  const [dual]=process.argv.slice(2);
  if(!dual)throw Error("usage: node checker.js sample.dual.gz");
  const read=p=>zlib.gunzipSync(fs.readFileSync(p)).toString("utf8");
  verify(read(dual),"");
}
