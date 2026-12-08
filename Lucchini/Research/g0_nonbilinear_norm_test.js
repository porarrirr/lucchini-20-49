"use strict";
function selfTest(){
  const g=a=>Number(a===3);
  const C=(a,b)=>((((a>>1)&1)&(b&1))^g(a)^g(b)^g(a^b))^((((a>>2)&1)&(b&1))<<1);
  const mul=(a,b)=>a^b^(C(a&7,b&7)<<3), sq=x=>mul(x,x), lo=x=>x&7;
  const ctr=(a,z)=>a^(z<<3);
  let bilinearFails=0,pairChecks=0,shiftChecks=0,mixedNonzero=0,cocycleChecks=0;
  for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++){
    if((C(a,b)^C(a^b,c)^C(b,c)^C(a,b^c))!==0)throw Error("cocycle");
    cocycleChecks++;
    if((C(a^b,c)^C(a,c)^C(b,c))!==0)bilinearFails++;
  }
  if(!bilinearFails)throw Error("need genuinely nonbilinear control");
  for(let a=0;a<32;a++)for(let b=0;b<32;b++)for(let u=0;u<32;u++)for(let k=0;k<4;k++){
    const v=lo(u)|(k<<3);
    if(sq(mul(mul(u,a),mul(v,b)))!==sq(mul(a,b)))throw Error("period two");
    pairChecks++;
  }
  for(let seed=0;seed<1024;seed++){
    const F=[0,1,2,3].map(i=>(seed*(1+2*i)+(seed>>>(1+i))+9*i)&31);
    for(let a=0;a<8;a++)for(let z=0;z<4;z++){
      let actual=0,base=0,sum=0;
      for(let i=0;i<4;i++){
        const x=mul(a^(((seed>>(i+1))&3)<<3),F[i]);
        const shift=(i&1) ? ((z<<1)|(z>>>1))&3 : (i===0 ? z:0);
        actual=mul(ctr(x,shift),actual);base=mul(x,base);sum^=shift;
      }
      if(actual!==ctr(base,sum))throw Error("central shift");
      shiftChecks++;if(sum)mixedNonzero++;
    }
  }
  return {cocycleChecks,bilinearFails,pairChecks,shiftChecks,mixedNonzero};
}
if(typeof module!=="undefined" && require.main===module)console.log(JSON.stringify(selfTest()));
if(typeof module!=="undefined")module.exports={selfTest};
