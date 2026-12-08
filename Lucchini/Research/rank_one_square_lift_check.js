"use strict";
// Exact local controls; no Lean verification or global group search.
function regression() {
  const assert = (x, msg) => { if (!x) throw Error(msg); };
  const mul4 = (a,b) => { let r=0; for(let i=0;i<2;i++) if((b>>i)&1) r^=a<<i; if(r&4) r^=7; return r; };
  const decode = w => [w&3,(w>>2)&3,(w>>4)&3,(w>>6)&3];
  const encode = a => a[0]|a[1]<<2|a[2]<<4|a[3]<<6;
  const mat = (h,w) => {const [a,b,c,d]=decode(h),[e,f,g,i]=decode(w);return encode([mul4(a,e)^mul4(b,g),mul4(a,f)^mul4(b,i),mul4(c,e)^mul4(d,g),mul4(c,f)^mul4(d,i)]);};
  const det = w => {const [a,b,c,d]=decode(w);return mul4(a,d)^mul4(b,c);};
  const I=encode([1,0,0,1]), cover=new Set(), H=[];
  for(let h=0;h<256;h++) if(det(h)===1) H.push(h);
  let involutions=0;
  for(const h of H) if(h!==I&&mat(h,h)===I){involutions++;for(let w=0;w<256;w++)cover.add(w^mat(h,w));}
  assert(H.length===60&&involutions===15&&cover.size===76,"SL2(4) counts");
  for(let w=0;w<256;w++)assert(cover.has(w)===(det(w)===0),"rank-one square cover");
  for(const h of H)for(let w=0;w<256;w++)assert(det(mat(h,w))===det(w),"det invariance");
  const run = (name,m,size,mul,inv,proj,rankOne,expectRoots,expectWitness) => {
    const pow=(a,n)=>{let r=0;while(n-- >0)r=mul(r,a);return r;};
    const comm=(a,b)=>mul(mul(inv(a),inv(b)),mul(a,b));
    const cs=new Set(), ts=new Set(), top=new Map(), roots=new Set();
    let witness=false, pairCount=0, rigid=true;
    const mp=Array.from({length:size},(_,i)=>pow(i,m));
    for(let i=0;i<size;i++){
      const w=proj(i);
      if(w===0||rankOne(w)) assert(mp[i]===0,"BAD power");
      if(pow(i,m/2)===0)roots.add(w);
      if(mp[i]!==0){witness=true;assert(pow(i,2*m)===0,"witness order");}
      if(top.has(w)&&top.get(w)!==mp[i])rigid=false;top.set(w,mp[i]);
      for(let j=0;j<size;j++){
        const c=comm(j,i);cs.add(c);
        assert(pow(c,m)===0,"commutator exponent");
        assert(mp[mul(i,j)]===mul(mul(mp[i],mp[j]),pow(c,m/2)),"power formula");
        pairCount++;
      }
    }
    for(const c of cs)for(let p=0;p<size;p++){
      const t=comm(c,p);ts.add(t);
      assert(pow(t,m/2)===0,"triple exponent");
      for(const q of [0,1,size-1])assert(comm(t,q)===0,"triple central");
    }
    const rootsOk=Array.from(top.keys()).filter(rankOne).every(w=>roots.has(w));
    assert(rootsOk===expectRoots&&witness===expectWitness&&rigid,"expected features");
    let cmax=1,tmax=1;for(const c of cs){let n=1;while(pow(c,n)!==0)n*=2;cmax=Math.max(cmax,n);}
    for(const t of ts){let n=1;while(pow(t,n)!==0)n*=2;tmax=Math.max(tmax,n);}
    if(rootsOk&&witness)assert(cmax===m&&tmax===m/2,"necessary exact exponents");
    return {name,size,m,pairCount,rootsOk,witness,rigid,cmax,tmax};
  };
  const results=[];
  for(const n of [4,8]){
    const m=4,size=n*2*m, pack=(r,s,z)=>r+n*s+2*n*z;
    const unpack=i=>[i%n,Math.floor(i/n)%2,Math.floor(i/(2*n))];
    const mul=(i,j)=>{const [r,s,z]=unpack(i),[a,b,c]=unpack(j);return pack((r+(s?-a:a)+n)%n,s^b,(z+c)%m);};
    const inv=i=>{const [r,s,z]=unpack(i);return pack((s?r:n-r)%n,s,(m-z)%m);};
    const proj=i=>{const [r,s]=unpack(i),v=r&1;return (s^v)|v<<1;};
    results.push(run("D"+2*n+" x C4",m,size,mul,inv,proj,w=>w===1||w===2,true,n===8));
  }
  for(const m of [4,8]){
    const pack=(a,b,c)=>a+m*b+m*m*c, unpack=i=>[i%m,Math.floor(i/m)%m,Math.floor(i/(m*m))];
    const mul=(i,j)=>{const [a,b,c]=unpack(i),[d,e,f]=unpack(j);return pack((a+d)%m,(b+e)%m,(c+f+b*d)%m);};
    const inv=i=>{const [a,b,c]=unpack(i);return pack((m-a)%m,(m-b)%m,(m*m-c+a*b)%m);};
    const proj=i=>{const [a,b]=unpack(i);return (a&1)|((b&1)<<1);};
    results.push(run("Heisenberg Z/"+m,m,m**3,mul,inv,proj,w=>w===1||w===2,false,true));
  }
  return {field:{H:H.length,involutions,covered:cover.size,detChecks:H.length*256},results};
}
console.log(JSON.stringify(regression(), null, 2));
