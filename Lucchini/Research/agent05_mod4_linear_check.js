'use strict';
// Exhaustive rank-two controls for the mod-four square-character formula.
function checkMod4Linear() {
  let checks=0,evenKernelChecks=0,centralLiftChecks=0;
  const require=(b,msg)=>{if(!b)throw Error(msg)};
  for(let matrix=0;matrix<16;matrix++){
    const B=(a,b)=>((matrix&1?a[0]*b[0]:0)+(matrix&2?a[0]*b[1]:0)+(matrix&4?a[1]*b[0]:0)+(matrix&8?a[1]*b[1]:0))&3;
    const mul=(a,b)=>[(a[0]+b[0])&3,(a[1]+b[1])&3,(a[2]+b[2]+B(a,b))&3];
    const id=[0,0,0];
    for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let z=0;z<4;z++) {
      let p=[a,b,z],p2=mul(p,p);
      if((a&1)===0&&(b&1)===0){require(p2[0]===0&&p2[1]===0&&p2[2]===2*(z&1),"reduction kernel");
        if(z&1)centralLiftChecks++;else evenKernelChecks++}
      let p4=mul(p2,p2),p8=mul(p4,p4);require(p8.every(x=>x===0),"exponent eight");
    }
    for(let u=0;u<8;u++)for(let v=0;v<8;v++){
      let p=[u&1,(u>>1)&1,(u>>2)&1],q=[v&1,(v>>1)&1,(v>>2)&1];
      let alpha=mul(p,p)[2],gamma=mul(q,q)[2],beta=(B(p,q)-B(q,p))&3;
      let pp=[id],qq=[id];for(let k=1;k<8;k++){pp.push(mul(pp[k-1],p));qq.push(mul(qq[k-1],q))}
      for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<4;c++){
        let g=mul(mul(pp[a],qq[b]),[0,0,c*beta&3]),s=mul(g,g);
        require(s[2]===((a*alpha+b*gamma-(2*c+a*b)*beta)&3),"doubled-log linear character");
        require(s[0]===((2*a*p[0]+2*b*q[0])&3)&&s[1]===((2*a*p[1]+2*b*q[1])&3),"vector square");
        checks++;
      }
    }
  }
  return {checks,evenKernelChecks,centralLiftChecks};
}
if(typeof module!=='undefined') module.exports=checkMod4Linear;
if(typeof require!=='undefined' && require.main===module) console.log(JSON.stringify(checkMod4Linear()));
