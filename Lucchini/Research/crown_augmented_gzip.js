// Optional portable decoder for environments without Node zlib.
function unzip(b64) {
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",m=new Int16Array(128).fill(-1);
  for(let i=0;i<64;i++)m[alphabet.charCodeAt(i)]=i;
  const a=new Uint8Array(Math.floor(b64.length*3/4));let p=0,b=0,n=0;
  for(let i=0;i<b64.length;i++){let c=b64.charCodeAt(i),v=c<128?m[c]:-1;if(v<0)continue;b=(b<<6)|v;n+=6;if(n>=8){n-=8;a[p++]=b>>>n&255}}
  const bytes=a.subarray(0,p);if(bytes[0]!==31||bytes[1]!==139||bytes[2]!==8||bytes[3]!==0)throw Error("gzip header");
  let pos=10,buf=0,nb=0;
  function get(k){while(nb<k){buf|=bytes[pos++]<<nb;nb+=8}let v=buf&((1<<k)-1);buf>>>=k;nb-=k;return v}
  function tree(lens){let max=Math.max(...lens),count=new Int32Array(max+1),next=new Int32Array(max+1);
    for(let l of lens)if(l)count[l]++;let c=0;for(let l=1;l<=max;l++){c=(c+count[l-1])<<1;next[l]=c}
    const table=new Int32Array(1<<max);
    for(let s=0;s<lens.length;s++){let l=lens[s];if(!l)continue;let x=next[l]++,r=0;for(let j=0;j<l;j++)r=(r<<1)|(x>>>j&1);
      for(let j=r;j<table.length;j+=1<<l)table[j]=(s<<5)|l}
    return [table,max]}
  function sym([t,k]){while(nb<k){buf|=bytes[pos++]<<nb;nb+=8}let v=t[buf&((1<<k)-1)],l=v&31;if(!l)throw Error("invalid Huffman code");buf>>>=l;nb-=l;return v>>>5}
  const size=(bytes[p-4]|bytes[p-3]<<8|bytes[p-2]<<16|bytes[p-1]<<24)>>>0,out=new Uint8Array(size);let o=0,last=0;
  const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],
    le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],
    db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],
    de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  while(!last){last=get(1);let type=get(2),lt,dt;
    if(type===0){get(nb%8);let len=get(16),not=get(16);if((len^not)!==65535)throw Error("stored size");while(len--)out[o++]=get(8);continue}
    if(type===1){lt=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));dt=tree(new Array(32).fill(5))}
    else if(type===2){let nl=get(5)+257,nd=get(5)+1,nc=get(4)+4,order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=new Array(19).fill(0);
      for(let i=0;i<nc;i++)cl[order[i]]=get(3);
      const ct=tree(cl),lens=[];while(lens.length<nl+nd){let s=sym(ct);if(s<16)lens.push(s);else{let count=s===16?get(2)+3:s===17?get(3)+3:get(7)+11,v=s===16?lens[lens.length-1]:0;while(count--)lens.push(v)}}
      if(lens.length!==nl+nd)throw Error("code lengths");lt=tree(lens.slice(0,nl));dt=tree(lens.slice(nl))
    }else throw Error("block type");
    while(true){let s=sym(lt);if(s<256)out[o++]=s;else if(s===256)break;else{let i=s-257,len=lb[i]+get(le[i]),j=sym(dt),dist=db[j]+get(de[j]);if(dist>o||o+len>size)throw Error("backref");while(len--){out[o]=out[o-dist];o++}}}
  }
  if(o!==size)throw Error("gzip length");
  let crc=0xffffffff;const ct=new Uint32Array(256);for(let i=0;i<256;i++){let v=i;for(let j=0;j<8;j++)v=(v>>>1)^((v&1)?0xedb88320:0);ct[i]=v}
  for(let x of out)crc=(crc>>>8)^ct[(crc^x)&255];crc=(crc^0xffffffff)>>>0;
  const exp=(bytes[p-8]|bytes[p-7]<<8|bytes[p-6]<<16|bytes[p-5]<<24)>>>0;if(crc!==exp)throw Error("gzip CRC");
  let chunks=[];for(let i=0;i<size;i+=32768)chunks.push(String.fromCharCode(...out.subarray(i,i+32768)));return chunks.join("")
}
if(typeof module!=="undefined")module.exports=unzip;
