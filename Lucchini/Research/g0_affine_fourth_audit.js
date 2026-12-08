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
if(require.main===module){
  if(process.argv.length!==4)throw Error("usage: node g0_affine_fourth_audit.js G0.bin REPLAY_SOURCE_DIR");
  const path=require("node:path"), fs=require("node:fs");
  const dir=path.resolve(process.argv[3]);
  const Q=require(path.join(dir,"g0_wreath_presentation_audit.js")).buildQ();
  const {decodeCrown38}=require(path.join(dir,"g0_wreath_certificate_replay.js"));
  console.log(JSON.stringify(audit(decodeCrown38(fs.readFileSync(process.argv[2]),Q),Q)));
}
module.exports={audit};
