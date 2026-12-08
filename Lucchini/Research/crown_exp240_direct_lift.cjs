// Exact mod-4 lift of the pinned #93 scalar crown certificate.
// This checks all canonical BAD lifts at the root. Full normal-core
// certification is a separate required replay, documented in the note.
function directLift(dualText) {
 const check=(b,m)=>{if(!b)throw Error(m)};
 const fm=(a,b)=>{let c=(b&1?a:0)^(b&2?a<<1:0);return c^(c&4?7:0)};
 const dec=x=>[x&3,x>>2&3,x>>4&3,x>>6&3],enc=a=>a[0]|a[1]<<2|a[2]<<4|a[3]<<6;
 const det=x=>{let [a,b,c,d]=dec(x);return fm(a,d)^fm(b,c)};
 const mat=(a,b)=>[fm(a[0],b[0])^fm(a[1],b[2]),fm(a[0],b[1])^fm(a[1],b[3]),fm(a[2],b[0])^fm(a[3],b[2]),fm(a[2],b[1])^fm(a[3],b[3])];
 const H=Array.from({length:256},(_,i)=>i).filter(i=>det(i)===1),hi=new Int32Array(256).fill(-1);
 H.forEach((h,i)=>hi[h]=i);
 const hm=H.map(a=>H.map(b=>hi[enc(mat(dec(a),dec(b)))]));
 const act=H.map(a=>Array.from({length:256},(_,b)=>{let [x,y,z,t]=dec(b),[p,q,r,s]=dec(a);return enc([fm(p,x)^fm(q,y),fm(r,x)^fm(s,y),fm(p,z)^fm(q,t),fm(r,z)^fm(s,t)])}));
 const id=hi[65]<<8,gs=[id|65,hi[84]<<8,hi[148]<<8],N=15360;
 const mul=(a,b)=>(hm[a>>8][b>>8]<<8)|((a&255)^act[a>>8][b&255]);
 const bad=q=>{if((q>>8)===(id>>8)&&det(q&255))return 0;if(q===id)return 1;let s=mul(q,q);return s===id?2:mul(s,s)===id?4:0};
 const q=[id], ix=new Int32Array(N).fill(-1), tree=new Uint8Array(N*3), next=new Int32Array(N*3), words=[[]];ix[id]=0;
 for(let i=0;i<q.length;i++)for(let j=0;j<3;j++){
  let a=mul(q[i],gs[j]);if(ix[a]<0){ix[a]=q.length;q.push(a);tree[3*i+j]=1;words.push([...words[i],j]);}next[3*i+j]=ix[a];
 }
 check(q.length===N,"generation");
 const rev=[],coord=new Int32Array(N*3).fill(-1);
 for(let e=0;e<N*3;e++)if(!tree[e]){coord[e]=rev.length;rev.push(e)}
 const lines=dualText.trim().split(/\r?\n/),[tag,ds,ns]=lines[0].split(/\s+/),d=+ds,n=+ns;
 check(tag==="crown-central-dual-v1"&&d===173&&n===30721&&n===rev.length&&lines.length===n+d+2,"shape");
 const parse=s=>s.trim().split(/\s+/).reduce((v,a,i)=>v|(BigInt("0x"+a)<<BigInt(64*i)),0n);
 const bit=(x,i)=>Number((x>>BigInt(i))&1n),sq=parse(lines[1]),cross=lines.slice(2,d+2).map(parse);
 check(sq<(1n<<BigInt(d))&&cross.every((x,i)=>x<(1n<<BigInt(i))),"triangular shape");
 // omega(a,b) = sum_i sq_i a_i b_i + sum_{j<i} cross_ij a_i b_j
 const cols=Array.from({length:d},(_,j)=>Array.from({length:d-j},(_,k)=>j+k).filter(i=>i===j?bit(sq,i):bit(cross[i],j)));
 const images=lines.slice(d+2).map(s=>{let [z,...a]=s.trim().split(/\s+/),v=parse(a.join(" "));check((z==="0"||z==="1")&&v<(1n<<BigInt(d)),"image");let support=[];for(let i=0;i<d;i++)if(bit(v,i))support.push(i);return {z:+z,support,mask:null};});
 function mask(im){if(im.mask===null){let a=new Uint8Array(d);for(let j of im.support)for(let i of cols[j])a[i]=(a[i]+1)&3;im.mask=a;}return im.mask}
 function omega(a,b){let v=0;for(let j=0;j<d;j++)if(b[j])for(let i of cols[j])v+=a[i]*b[j];return v&3}
 function square(a,z){return [Uint8Array.from(a,x=>2*x&3),(2*z+omega(a,a))&3]}
 function iszero(a){return a.every(x=>x===0)}
 function evaluate(w,k,start=0){let v=start,a=new Uint8Array(d),z=0;for(let l=0;l<k;l++)for(let j of w){let e=3*v+j,ci=coord[e];if(ci>=0){let im=images[ci],m=mask(im),b=0;for(let i=0;i<d;i++)b+=a[i]*m[i];z=(z+im.z+b)&3;for(let i of im.support)a[i]=(a[i]+1)&3;}v=next[e];}return {v,a,z}}
 check(coord[3]===0&&images[0].support.length===1&&images[0].support[0]===0&&images[0].z===0&&bit(sq,0)===1,"target chord");
 const t=evaluate([0],4),u=evaluate([0],8),u2=square(t.a,t.z);
 check(t.v===0&&u.v===0&&iszero(u.a)&&u.z===2&&iszero(u2[0])&&u2[1]===2,"good eighth");
 const theta=((2*t.z-omega(t.a,t.a))%4+4)%4;check(theta===2,"target functional");
 let counts={1:0,2:0,4:0},checks=0;
 for(let i=0;i<N;i++){let b=bad(q[i]);if(!b)continue;counts[b]++;
  let s=evaluate(words[i],4),v=evaluate(words[i],8),p=square(s.a,s.z);
  check(s.v===0&&v.v===0&&s.a.every(x=>!(x&1))&&!(s.z&1),"BAD root reduction");
  check(iszero(v.a)&&v.z===0&&iszero(p[0])&&p[1]===0,"BAD root eighth");
  check(((2*s.z-omega(s.a,s.a))&3)===0,"BAD root functional");checks++;
 }
 check(counts[1]===1&&counts[2]===315&&counts[4]===3600,"BAD counts");
 // Exhaust all possible binary bilinear forms in dimension 2 and all
 // 64 elements of their Z4 lifts. The square test must be exact.
 let small=0,expChecks=0,products=0;
 for(let m=0;m<16;m++){
  const w=(a,b)=>((m&1?a[0]*b[0]:0)+(m&2?a[0]*b[1]:0)+(m&4?a[1]*b[0]:0)+(m&8?a[1]*b[1]:0))&3;
  const el=Array.from({length:64},(_,i)=>[[i&3,(i>>2)&3],(i>>4)&3]);
  const prod=(x,y)=>[[(x[0][0]+y[0][0])&3,(x[0][1]+y[0][1])&3],(x[1]+y[1]+w(x[0],y[0]))&3];
  const zero=x=>x[0].every(v=>v===0)&&x[1]===0;
  for(let x of el){
   let s=prod(x,x),f=prod(s,s),e=prod(f,f);check(zero(s)===(x[0].every(v=>!(v&1))&&!(x[1]&1)),"small square iff");small++;
   check(zero(e),"small exponent");expChecks++;
   for(let y of el){let p=prod(x,y),a=x[0],b=y[0],th=z=>((2*z[1]-w(z[0],z[0]))&3);
    check(th(p)===((th(x)+th(y)+w(a,b)-w(b,a))&3),"linear doubled-log identity");products++;
   }
  }
 }
 return {Q:N,rank:n,d,fullRelationCoordinates:n*(n+1)/2,counts,canonicalBadEighthChecks:checks,goodEighth:[0,u.z],thetaTarget:theta,smallSquareTests:small,smallExponentTests:expChecks,doubledLogProductTests:products};
}
if(typeof module!=="undefined"){
 module.exports={directLift};
 if(require.main===module){const fs=require("node:fs"),zlib=require("node:zlib"),crypto=require("node:crypto");
 const raw=fs.readFileSync(process.argv[2]);const hash=crypto.createHash("sha256").update(raw).digest("hex");
 if(hash!=="492e44a0b1f5a7af1af522a040f50927e743bd14473dda1c4a1118fa0059316b")throw Error("pinned input SHA256 mismatch");
 console.log(JSON.stringify(directLift(zlib.gunzipSync(raw).toString("utf8")),null,2));}
}
