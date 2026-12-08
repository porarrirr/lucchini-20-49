// Compare direct and affine fourth-power checks on the pinned #153 payload.
"use strict";
function audit(data, Q) {
  const {n, gens, mul, bad} = Q;
  const ck=(x,m)=>{if(!x)throw Error(m);};
  const C=data.coc.map(r=>r.map(BigInt));
  const phi=data.phi.map(x=>BigUint64Array.from(x,BigInt));
  const L=data.lifts.map(x=>BigUint64Array.from(x,BigInt));
  const axes=[1n,2n,4n];
  const low=x=>Number(x&7n);
  const kMul=(a,b)=>(a^b)^(C[low(a)][low(b)]<<3n);
  for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++){
    ck((C[a^b][c]^C[a][c]^C[b][c])===0n,"left bilinearity");
    ck((C[a][b^c]^C[a][b]^C[a][c])===0n,"right bilinearity");
  }
  for(let p=0;p<n;p++)for(let i=0;i<38;i++)
    ck(low(phi[i][p])===(i<3?(1<<i):0),"phi does not preserve parity");
  const todo=[0],pred=new Int32Array(n).fill(-1),edge=new Uint8Array(n);
  pred[0]=0;
  for(let i=0;i<todo.length;i++)for(let j=0;j<3;j++){
    const x=mul(todo[i],gens[j]);
    if(pred[x]===-1){pred[x]=todo[i];edge[x]=j;todo.push(x);}
  }
  ck(todo.length===n,"not all Q vertices reached");
  const marking=t=>{
    const out=new BigUint64Array(n);
    const path=[];for(let x=t;x;x=pred[x])path.push(edge[x]);
    for(let q=0;q<n;q++){
      let p=q,v=0n;
      for(const j of path){v=kMul(L[j][p],v);p=mul(gens[j],p);}
      ck(p===mul(t,q),"positive word direction");
      out[q]=v;
    }return out;
  };
  function phiAt(v,q) {
    let out=0n;
    for(let i=0;i<38;i++)if((v>>BigInt(i))&1n)out=kMul(out,phi[i][q]);
    return out;
  }
  const check={involutions:0,orderFour:0,orbits2:0,orbits4:0,
    constantPoints:0,coefficientRows:0,directComparisons:0};
  for(const t of bad) {
    const order=mul(t,t)===0?2:4, f=marking(t), seen=new Uint8Array(n);
    if(order===2)check.involutions++;else check.orderFour++;
    for(let q=0;q<n;q++)if(!seen[q]){
      const p=[q];for(let a=1;a<=4;a++)p.push(mul(t,p[a-1]));
      ck(p[4]===q&&(p[2]===q)===(order===2),"orbit length");
      for(let i=0;i<order;i++)seen[p[i]]=1;
      if(order===2)check.orbits2++;else check.orbits4++;
      let base=0n;
      for(let i=0;i<4;i++)base=kMul(f[p[i]],base);
      ck(base===0n,"bad constant");
      check.constantPoints++;
      const odd=low(f[p[1]]^f[p[3]]);
      const deriv=new BigUint64Array(38);
      for(let j=0;j<38&&order===4;j++){
        for(let i=1;i<=4;i++)deriv[j]^=phi[j][p[i]]>>3n;
        if(j<3)deriv[j]^=C[1<<j][odd]^C[odd][1<<j];
        ck(deriv[j]===0n,"bad affine coefficient "+j);
        check.coefficientRows++;
      }
      // Compare closed formula and direct collection for every parity
      // and a deterministic mixed central label, one point per orbit.
      for(let a=0;a<8;a++){
        const v=BigInt(a)|((BigInt((q+2654435761*t+97*a)>>>0)^0x57abcdef1n)<<3n);
        let actual=0n, expect=base;
        for(let i=0;i<4;i++)actual=kMul(kMul(phiAt(v,p[i+1]),f[p[i]]),actual);
        for(let j=0;j<38;j++)if((v>>BigInt(j))&1n)expect^=deriv[j]<<3n;
        ck(actual===expect,"affine/direct disagreement");
        check.directComparisons++;
      }
    }
  }
  return check;
}

function formulaSelfTest() {
  // Noncommutative bilinear cocycle with two independent central directions.
  const C=(a,b)=>BigInt((((a>>1)&1)&(b&1))^((a&1)&(b&1))^
    ((((a>>2)&1)&((b>>1)&1))<<1));
  const lo=x=>Number(x&7n), mul=(x,y)=>(x^y)^(C(lo(x),lo(y))<<3n);
  let trials=0, nonzero=0;
  for(const period of [2,4])for(let seed=0;seed<256;seed++){
    const f=Array.from({length:4},(_,i)=>BigInt((seed*(17+2*(i%period))+23*(i%period))&31));
    const T=Array.from({length:4},(_,i)=>[0,1,2].map(j=>BigInt((seed>>j^i%period^j)&3)));
    const F=Array.from({length:4},(_,i)=>[0,1].map(j=>BigInt((seed>>j^(i%period)*3)&3)));
    const phi=(x,i)=>{
      let z=0n;for(let j=0;j<3;j++)if(x>>BigInt(j)&1n)z^=T[i][j];
      for(let j=0;j<2;j++)if(x>>BigInt(3+j)&1n)z^=F[i][j];
      return (x&7n)|(z<<3n);
    };
    const base=f.reduce((v,w)=>mul(w,v),0n);
    const odd=lo(f[1]^f[3]);
    for(let x=0n;x<32n;x++){
      let direct=0n, delta=C(lo(x),odd)^C(odd,lo(x));
      for(let i=0;i<4;i++) {
        direct=mul(mul(phi(x,(i+1)%4),f[i]),direct);
        delta^=phi(x,i)>>3n;
      }
      if(direct!==(base^(delta<<3n)))throw Error("synthetic formula");
      if(period===2&&delta!==0n)throw Error("synthetic period-two cancellation");
      if(delta!==0n)nonzero++;
      trials++;
    }
  }
  // Explicit nonzero derivative distinguishes omission of the cocycle cross term.
  const d=[0n,1n,0n,0n], a=2n;
  const cross=C(lo(a),lo(d[1]))^C(lo(d[1]),lo(a));
  if(cross===0n)throw Error("missing polarization negative control");
  return {trials,nonzero,crossTermNegativeControl:true};
}

if(typeof module!=="undefined"&&require.main===module&&process.argv[2]==="--self-test"){
  console.log(JSON.stringify(formulaSelfTest()));
}else if(typeof module!=="undefined"&&require.main===module){
  if(process.argv.length!==4)throw Error("usage: node g0_affine_fourth_audit.js G0.bin REPLAY_SOURCE_DIR");
  const path=require("node:path"), fs=require("node:fs");
  const dir=path.resolve(process.argv[3]);
  const Q=require(path.join(dir,"g0_wreath_presentation_audit.js")).buildQ();
  const {decodeCrown38}=require(path.join(dir,"g0_wreath_certificate_replay.js"));
  console.log(JSON.stringify(audit(decodeCrown38(fs.readFileSync(process.argv[2]),Q),Q)));
}
if(typeof module!=="undefined")module.exports={audit,formulaSelfTest};
