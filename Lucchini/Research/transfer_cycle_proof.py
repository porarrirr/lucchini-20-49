#!/usr/bin/env python3
from itertools import product
from time import monotonic
import sys

def run(mode):
 q=2 if mode=='small' else 4; bits=q.bit_length()-1; mask=q-1; wm=(1<<(4*bits))-1
 def fm(a,b):
  r=0
  while b:
   if b&1:r^=a
   b>>=1;a<<=1
   if a&q:a^=3 if q==2 else 7
  return r
 def enc(a,b,c,d):return a|(b<<bits)|(c<<(2*bits))|(d<<(3*bits))
 I=(1,0,0,1)
 def mm(a,b):return tuple(fm(a[2*i],b[j])^fm(a[2*i+1],b[2+j]) for i in range(2) for j in range(2))
 hs=[I]+[h for h in product(range(q),repeat=4) if h!=I and fm(h[0],h[3])^fm(h[1],h[2])==1] if mode=='global' else [(1,a,0,1) for a in range(q)]
 hi={h:i for i,h in enumerate(hs)}; ht=[[hi[mm(h,k)] for k in hs] for h in hs]; acts=[]
 for a,b,c,d in hs:
  row=[]
  for w in range(wm+1):
   e,f,g,h=[(w>>(i*bits))&mask for i in range(4)]
   row.append(enc(fm(a,e)^fm(b,f),fm(c,e)^fm(d,f),fm(a,g)^fm(b,h),fm(c,g)^fm(d,h)))
  acts.append(row)
 def mul(a,b):
  h=a>>(4*bits);k=b>>(4*bits)
  return ((a&wm)^acts[h][b&wm])|(ht[h][k]<<(4*bits))
 x=enc(1,0,0,1)
 if mode=='global':gens=[x,hi[(0,1,1,1)]<<(4*bits),hi[(0,1,1,2)]<<(4*bits)]
 elif mode=='small':gens=[x,enc(0,1,0,0),enc(0,0,0,1),1<<(4*bits)]
 else:gens=[x,enc(0,1,0,0),enc(0,2,0,0),enc(0,0,0,2),1<<(4*bits),2<<(4*bits)]
 d=len(gens);elems=[0];pos={0:0};tree=set();parents=[None];adj=[]
 for a in elems:
  row=[]
  for j,g in enumerate(gens):
   b=mul(a,g)
   if b not in pos:pos[b]=len(elems);elems.append(b);tree.add((pos[a],j));parents.append((pos[a],j))
   row.append(pos[b])
  adj.append(row)
 n=len(elems);m=n*d-n+1;edges=[];k=0
 assert n==len(hs)*(wm+1)
 for i in range(n):
  row=[]
  for j in range(d):
   if (i,j) in tree:row.append(0)
   else:row.append(1<<k);k+=1
  edges.append(row)
 assert k==m
 def good(a):
  if a>>(4*bits):return False
  e,f,g,h=[(a>>(i*bits))&mask for i in range(4)]
  return fm(e,h)!=fm(f,g)
 bad2=[];bad4=[]
 for a in elems:
  b=mul(a,a)
  if b==0 and a and not good(a):bad2.append(a)
  elif b and mul(b,b)==0 and a<mul(a,b):bad4.append(a)
 def add(u,v):a,b=u;c,d=v;return a^c,b^d^(a&c)
 def neg(u):a,b=u;return a,b^a
 binary={}
 def reduce2(z):
  while z:
   j=z.bit_length()-1;r=binary.get(j)
   if r is None:break
   z^=r
  return z
 def push2(z):
  z=reduce2(z)
  if z:binary[z.bit_length()-1]=z
 dual=[];small={}
 def compress():
  for i in range(m):
   r=binary.get(i)
   if r is None:dual.append(1<<i)
   else:
    for j,L in enumerate(dual):
     if (r&L).bit_count()&1:dual[j]=L|(1<<i)
  print('involution annihilator dimension',len(dual),flush=True)
 def signature(a,b=0):
  l=h=0
  for j,L in enumerate(dual):
   c=(a&L).bit_count();l|=(c&1)<<j;h|=(((c>>1)^(b&L).bit_count())&1)<<j
  return l,h
 def reduce_small(z):
  while z:
   r=small.get(z.bit_length()-1)
   if r is None:break
   z^=r
  return z
 def push_small(z):
  z=reduce_small(z)
  if z:small[z.bit_length()-1]=z
 target=edges[0][0]^edges[pos[x]][0];assert target
 def transfer(a):
  left=[pos[mul(a,b)] for b in elems];orb=[-1]*n;reps=[];orbits=[]
  for i in range(n):
   if orb[i]>=0:continue
   r=len(reps);reps.append(i);o=[];v=i
   for _ in range(2):
    assert orb[v]<0;orb[v]=r;o.append(v);v=left[v]
   assert v==i;orbits.append(o)
  paths=[None]*len(reps);paths[0]=0;queue=[0]
  for i in queue:
   r=reps[i]
   for j in range(d):
    t=orb[adj[r][j]];e=0
    for v in orbits[i]:e^=edges[v][j]
    assert not paths[i]&e
    if paths[t] is None:paths[t]=paths[i]^e;queue.append(t)
    else:push2(paths[i]^e^paths[t])
  assert len(queue)==len(reps)
 start=monotonic();print(f'{mode}: |Q|={n} rank={m} bad2={len(bad2)} bad4cyclic={len(bad4)}',flush=True)
 chosen=[]; subgroup={0}
 for a in bad2:
  if a in subgroup:continue
  chosen.append(a);queue=list(subgroup)
  for v in queue:
   for g in chosen:
    w=mul(v,g)
    if w not in subgroup:subgroup.add(w);queue.append(w)
  if len(subgroup)==n:break
 assert len(subgroup)==n
 print('generating bad involutions',chosen,flush=True)
 for a in chosen:
  transfer(a)
  print('generator',a,'binary rank',len(binary),'seconds',monotonic()-start,flush=True)
 for a in bad2:
  z=0;v=pos[a]
  while v:
   u,j=parents[v];z^=edges[pos[mul(a,elems[u])]][j];v=u
  push2(z)
 if reduce2(target)==0:
  print('KILLED by involutions only',flush=True);return False
 compress()
 import numpy as np, ctypes, pathlib
 dll=ctypes.CDLL(str(pathlib.Path(__file__).with_name('transfer_verify_proof.so')))
 dll.elim_init.argtypes=[ctypes.c_int];dll.elim_init.restype=None
 dll.elim_rank.restype=ctypes.c_int
 dll.elim_solve.argtypes=[ctypes.c_uint32,ctypes.c_void_p];dll.elim_solve.restype=None
 dll.elim_init(m);bytewidth=((m+63)//64)*8
 bad4.sort(key=lambda a:(a&wm,a>>(4*bits)))
 es=np.array(elems,dtype=np.int32);ix=np.empty(len(hs)*(wm+1),dtype=np.int32);ix[es]=np.arange(n,dtype=np.int32)
 ha=np.array(acts,dtype=np.int32);hm=np.array(ht,dtype=np.int32)
 left=np.empty((len(bad4),n),dtype=np.int32)
 for i,a in enumerate(bad4):
  h=a>>(4*bits);left[i]=ix[((a&wm)^ha[h,es&wm])|(hm[h,es>>(4*bits)]<<(4*bits))]
 adjarr=np.array(adj,dtype=np.int32);idx=np.array([[e.bit_length()-1 for e in row] for row in edges],dtype=np.int32)
 def candidate():
  t=signature(target)[0]
  alpha=next((a for a in range(1,1<<len(dual)) if (a&t).bit_count()%2 and all(not ((a&r).bit_count()%2) for r in small.values())),None)
  if alpha is None:return None
  lo=hi=0
  for j,L in enumerate(dual):
   if (alpha>>j)&1:lo,hi=add((lo,hi),(L,0))
  buf=ctypes.create_string_buffer(bytewidth);dll.elim_solve(alpha,buf);M=int.from_bytes(buf.raw,'little');hi^=M
  assert (lo&target).bit_count()%2
  vals=np.array([((lo>>j)&1)+2*((hi>>j)&1) for j in range(m)]+[0],dtype=np.int8)
  return lo,hi,vals[idx]
 dll.batch.argtypes=[ctypes.c_int]*3+[ctypes.c_void_p]*5+[ctypes.c_int]*2+[ctypes.c_void_p];dll.batch.restype=ctypes.c_int
 dualarr=np.array([[((L>>(64*j))&((1<<64)-1)) for j in range(bytewidth//8)] for L in dual],dtype=np.uint64)
 i=0
 while True:
  v=candidate()
  if v is None:
   dll.extract.argtypes=[ctypes.c_uint32,ctypes.c_char_p];dll.extract.restype=ctypes.c_int
   output=str(pathlib.Path(__file__).with_name('order4_proof.txt')).encode()
   count=dll.extract(signature(target)[0],output);assert count>=0
   print('order-four certificate rows',count,flush=True)
   print(f'KILLED after {i} passes; odd={dll.elim_rank()} binary={len(binary)} extra_even={len(small)} seconds={monotonic()-start:.3f}',flush=True);return False
  lo,hi,weights=v
  res=np.zeros(1<<len(dual),dtype=np.uint8)
  before=(dll.elim_rank(),len(small));cap=8 if before[0]<25000 else 2
  failures=dll.batch(n,d,len(bad4),adjarr.ctypes.data,left.ctypes.data,weights.ctypes.data,idx.ctypes.data,dualarr.ctypes.data,len(dual),cap,res.ctypes.data)
  assert failures>=0,failures
  if not failures:
   print(f'CERTIFICATE SURVIVES: checked {len(bad4)} cyclic groups; odd={dll.elim_rank()} binary={len(binary)} extra_even={len(small)} seconds={monotonic()-start:.3f}',flush=True)
   out=pathlib.Path(__file__).with_name('certificate_batch_'+mode+'.txt');out.write_text(f'{lo:x}\n{hi:x}\n');print('certificate',out,flush=True);return True
  for r in np.flatnonzero(res):push_small(int(r))
  assert before!=(dll.elim_rank(),len(small)),(before,failures)
  i+=1;print(f'pass {i}: failing groups={failures} odd={dll.elim_rank()} extra_even={len(small)} seconds={monotonic()-start:.3f}',flush=True)
if __name__=='__main__':run(sys.argv[1])
