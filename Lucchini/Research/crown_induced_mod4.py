"""Induce the local relation module to Q, impose all forbidden fourth powers.

Exact integer bitset calculation; no GAP group-library assumptions.
See research/strategies/sl2-4-abelian-kernel-induced-exclusion.md.
"""
import time,itertools,sys
from crown_sylow_mod4 import local_basis
from collections import deque
start=time.time()
M=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
def pmul(x,y):
 t=x>>8;return x^y^M[t][(y>>2)&3]^(M[t][(y>>6)&3]<<4)
odd0,even0,paths,words,s,x=local_basis()
start=time.time()
n=1024;r=len(s);E=n*r
# Tree edges eliminated via integral cycle projection.
tree={p[-1] for p in paths if p};non=[e for e in range(E) if e not in tree];D=len(non);idx={e:i for i,e in enumerate(non)}
print('cycle rank',D,flush=True)
def bits(x):
 while x:
  b=x&-x;yield b.bit_length()-1;x^=b
def project(z):
 v=0
 for e in bits(z):
  if e in idx:v|=1<<idx[e]
 return v
def add(a,b):l,h=a;m,k=b;return l^m,h^k^(l&m)
def neg(a):l,h=a;return l,h^l
odd={};even={}
def eadd(z):
 while z:
  p=z.bit_length()-1
  if p not in even:even[p]=z;return
  z^=even[p]
def insert(a):
 l,h=a
 while l:
  p=l.bit_length()-1
  if p not in odd:
   if (h>>p)&1:h^=l
   odd[p]=(l,h);eadd(l);return
  m,k=odd[p]
  if not (h>>p)&1:k^=m
  h^=k^(l&m);l^=m
 eadd(h)
for l,h in odd0.values():insert((project(l),project(h)))
for v in even0.values():insert((0,project(v)))
assert (len(odd),len(even))==(len(odd0),len(even0))
op=sum(1<<p for p in odd);ep=sum(1<<p for p in even);assert op&ep==op
free=[p for p in range(D) if p not in odd];di={p:i for i,p in enumerate(free)};d=len(free)
print('local quotient generators',d,'C4 rank',D-len(even),flush=True)
def ered(z):
 while z&ep:
  p=(z&ep).bit_length()-1;z^=even[p]
 return z
def ored(z):
 while z&op:
  p=(z&op).bit_length()-1;z^=odd[p][0]
 return z
def red(a):
 l,h=a
 while l&op:
  p=(l&op).bit_length()-1;m,k=odd[p]
  if not (h>>p)&1:k^=m
  h^=k^(l&m);l^=m
 return l,ered(h)
L={p:ored(v) for p,v in even.items() if p not in odd};lp=sum(1<<p for p in L)
assert all(v.bit_length()-1==p for p,v in L.items())
def enc(a):
 l,h=red(a);out=0
 while l:
  p=l.bit_length()-1
  if p not in L:raise ValueError('not 2-torsion')
  v=L[p];h^=l&v;l^=v;out^=1<<di[p]
 h=ered(h)
 for p in bits(h):out^=1<<di[p]
 return out
# Each local kernel generator represented by integral fundamental cycle.
cycles={}
for p in free:
 e=non[p];u,j=divmod(e,r);v=pmul(u,s[j]);cycles[p]=(paths[u]+(e,),paths[v])
def edges(es):
 l=h=0
 for e in es:
  p=idx.get(e)
  if p is not None:
   b=1<<p;h^=l&b;l^=b
 return l,h
def tcycle(p,g):
 pos,neg0=cycles[p]
 def trans(es):return (pmul(g,e//r)*r+e%r for e in es)
 return add(edges(trans(pos)),neg(edges(trans(neg0))))
def powword(w,k):
 u=0;es=[]
 for _ in range(k):
  for j in w:es.append(u*r+j);u=pmul(u,s[j])
 assert u==0
 return edges(es)
# Local P action on M[2], as matrices with bitvector columns.
actgen={}
for g in s:
 tr={p:tcycle(p,g) for p in free};cols=[]
 for p in free:
  if p in L:
   a=(0,0)
   for j in bits(L[p]):a=add(a,tr[j])
  else:
   l,h=tr[p];a=(0,l)
  cols.append(enc(a))
 actgen[g]=cols
print('local action matrices',round(time.time()-start,2),flush=True)
def lin(cols,v):
 z=0
 for i in bits(v):z^=cols[i]
 return z
def pact(g,v):
 # words[g] product s1*s2*...; action on vectors rightmost first.
 for j in reversed(words[g]):v=lin(actgen[s[j]],v)
 return v
# Test action law on all generator products and basis, using word representations.
for g in s:
 for h in s:
  for i in (0,d//2,d-1):assert pact(pmul(g,h),1<<i)==pact(g,pact(h,1<<i))
# rank-deficient r in W: image (1+r)M within M[2]. For r=1 this is 2M.
images={}
def vimage(q):
 if q in images:return images[q]
 b={}
 for p in free:
  v=enc(add((1<<p,0),tcycle(p,q)))
  while v:
   j=v.bit_length()-1
   if j not in b:b[j]=v;break
   v^=b[j]
 images[q]=list(b.values());return images[q]
# Q= W⋊SL2(F4) represented as integer (h index <<8)|w.
I=(1,0,0,1)
H=[h for h in itertools.product(range(4),repeat=4) if M[h[0]][h[3]]^M[h[1]][h[2]]==1];H.remove(I);H.insert(0,I);hi={h:i for i,h in enumerate(H)}
def mm(a,b):return tuple(M[a[2*i]][b[j]]^M[a[2*i+1]][b[2+j]] for i in range(2) for j in range(2))
HM=[[hi[mm(a,b)] for b in H]for a in H];HI=[next(j for j in range(60) if HM[i][j]==0) for i in range(60)]
def aw(h,w):
 a,b,c,d0=h;o=0
 for i in (0,4):
  u=(w>>i)&3;v=(w>>(i+2))&3;o|=(M[a][u]^M[b][v])<<i;o|=(M[c][u]^M[d0][v])<<(i+2)
 return o
HA=[[aw(h,w)for w in range(256)]for h in H]
def qm(x,y):return (HM[x>>8][y>>8]<<8)|((x&255)^HA[x>>8][y&255])
def qi(x):h=HI[x>>8];return (h<<8)|HA[h][x&255]
def good(q):
 if q>>8:return False
 a,b,c,d0=((q>>(2*i))&3 for i in range(4));return M[a][d0]!=M[b][c]
T=[hi[(1,t,0,1)]for t in range(4)];ti={h:t for t,h in enumerate(T)}
def toP(q):return (ti[q>>8]<<8)|(q&255)
# coset reps H/T (left cosets r_i T), and map h -> coset
cos=[];ci={}
for h in range(60):
 if h in ci:continue
 i=len(cos);cos.append(h)
 for t in T:ci[HM[h][t]]=i
assert len(cos)==15
# q r_i = r_{sigma(i)} p_i
@__import__('functools').lru_cache(None)
def labels(q):
 out=[]
 for i,h in enumerate(cos):
  v=qm(q,h<<8);j=ci[v>>8];p=toP(qm(HI[cos[j]]<<8,v));out.append((j,p))
 return out
# all forbidden conjugacy reps using Q conjugation (H and W generators sufficient)
qgen=[65,hi[(0,1,1,1)]<<8,hi[(0,1,1,2)]<<8]
seen={0};queue=[0]
for u in queue:
 for g in qgen:
  v=qm(u,g)
  if v not in seen:seen.add(v);queue.append(v)
assert len(seen)==15360
bad={q for q in range(15360) if not good(q) and qm(qm(q,q),qm(q,q))==0};assert len(bad)==3916
reps=[]
while bad:
 q=min(bad);reps.append(q);conj={q};todo=[q]
 for u in todo:
  for g in qgen:
   v=qm(qm(g,u),qi(g))
   if v not in conj:conj.add(v);todo.append(v)
 assert conj<=bad;bad-=conj
print('bad classes',len(reps),flush=True)
# GF2 quotient of induced M[2]. All forbidden fourth powers lie here.
basis={};work=deque();mask=(1<<d)-1

def insert2(v):
 while v:
  p=v.bit_length()-1
  if p not in basis:basis[p]=v;work.append(v);return
  v^=basis[p]
def has(v):
 while v:
  p=v.bit_length()-1
  if p not in basis:return False
  v^=basis[p]
 return True
def pair(i,j,p,v):return (v<<(i*d))^(pact(p,v)<<(j*d))
# target: q=x in W fixes cosets, fourth powers independent of lift.
target=0
for i,(j,p) in enumerate(labels(65)):
 assert i==j and p>>8==0 and good(p)
 target^=enc(powword(words[p],4))<<(i*d)
assert target
for q in reps:
 if q==0:continue
 lab=labels(q);constant=0
 for i,(j,p) in enumerate(lab):
  if j==i:continue
  if j<i:continue
  k,pj=lab[j];assert k==i
  rr=pmul(pj,p);assert rr>>8==0 and not good(rr)
  for v in vimage(rr):insert2(pair(i,j,p,v))
  # Choose the local labels in this orbit so their product is the chosen lift of rr.
  constant^=pair(i,j,p,enc(powword(words[rr],2)))
 insert2(constant)
 print('rep',q,'rank',len(basis),'images',len(images),'time',round(time.time()-start,2),'target killed',has(target),flush=True)
 if has(target):print('EXCLUDED: target killed by representative constraints',flush=True);sys.exit(0)
# Compute full Q-invariant span by generator actions; vectors dense across coset slots.
qactions=[labels(g)for g in qgen]
def qact(lab,v):
 out=0
 for i,(j,p) in enumerate(lab):
  w=(v>>(i*d))&mask
  if w:out^=pact(p,w)<<(j*d)
 return out
# check inverse compatibility on test vectors
for g in qgen:
 for i in (0,d,14*d+d-1):assert qact(labels(qi(g)),qact(labels(g),1<<i))==1<<i
count=0
while work:
 v=work.popleft()
 for lab in qactions:insert2(qact(lab,v))
 count+=1
 if count%100==0:print('closure',count,'rank',len(basis),'queue',len(work),'time',round(time.time()-start,2),flush=True)
 if has(target):print('EXCLUDED: target killed by Q closure',count,len(basis),flush=True);sys.exit(0)
raise AssertionError(('target survives global closure',len(basis)))
