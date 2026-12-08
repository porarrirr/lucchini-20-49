"""Exact Z/4 relation-lattice exclusion for the SL2(4) crown (PR #18).
Stdlib only; no GAP or Lean dependency. The script uses a subset of the
forbidden powers and norm relations. A KILLED result is sufficient.
"""
from itertools import product
import time,sys
F=range(4)
def mul(a,b):
 r=0
 while b:
  if b&1:r^=a
  b>>=1;a<<=1
  if a&4:a^=7
 return r
def dot(a,b,c,d):return mul(a,b)^mul(c,d)
def mm(g,h):
 a,b,c,d=g;e,f,i,j=h
 return (dot(a,e,b,i),dot(a,f,b,j),dot(c,e,d,i),dot(c,f,d,j))
def mv(h,v):
 a,b,c,d=h;x,y=v
 return (dot(a,x,b,y),dot(c,x,d,y))
I=(1,0,0,1); Z=(0,0); one=(Z,Z,I)

class Mod4:
 def __init__(self):self.odd={};self.even={}
 @staticmethod
 def sub(a,b,k):
  l,h=a;u,v=b
  if k==2:return l,h^u
  if k==3:return l^u,h^v^(l&u)
  return l^u,h^v^u^(l&u)
 def reduce(self,a):
  l,h=a
  while l:
   i=(l&-l).bit_length()-1
   if i not in self.odd:return l,h,i
   l,h=self.sub((l,h),self.odd[i],1+2*((h>>i)&1))
  return l,h,None
 def add(self,a):
  l,h,i=self.reduce(a)
  if i is None:
   self.add2(h);return
  if (h>>i)&1:h^=l
  self.odd[i]=(l,h)
  self.add2(l)
 def add2(self,b):
  while b:
   i=(b&-b).bit_length()-1
   if i in self.even:b^=self.even[i]
   else:self.even[i]=b;return
 def has2(self,b):
  while b:
   i=(b&-b).bit_length()-1
   if i in self.even:b^=self.even[i]
   else:return False
  return True

class FastMod4(Mod4):
 def __init__(self):
  super().__init__();self.masks=None;self.small={};self.base_rank=0
 def freeze(self,n):
  free=[i for i in range(n) if i not in self.even]
  masks=[1<<i for i in free]
  for i,row in sorted(self.even.items(),reverse=True):
   b=1<<i
   for j,m in enumerate(masks):
    if (m&row).bit_count()&1:masks[j]=m|b
  assert all(self.project(row,masks)==0 for row in self.even.values())
  self.masks=masks;self.base_rank=len(self.even)
 @staticmethod
 def project(b,masks):return sum(((b&m).bit_count()&1)<<i for i,m in enumerate(masks))
 def add2(self,b):
  if self.masks is None:return super().add2(b)
  b=self.project(b,self.masks)
  while b:
   i=(b&-b).bit_length()-1
   if i in self.small:b^=self.small[i]
   else:self.small[i]=b;return
 def has2(self,b):
  if self.masks is None:return super().has2(b)
  b=self.project(b,self.masks)
  while b:
   i=(b&-b).bit_length()-1
   if i in self.small:b^=self.small[i]
   else:return False
  return True
 def evenrank(self):return len(self.even)+len(self.small)

class LinearMod4:
 """Z4 submodule elimination modulo an even submodule, using evaluations."""
 def __init__(self,old):
  assert old.masks is not None
  self.masks=old.masks;self.base_rank=old.base_rank;self.small=dict(old.small);self.odd={}
  for r in old.odd.values():self.add(r)
 def evaluate(self,r):
  l,h=r;el=eh=0
  for i,m in enumerate(self.masks):
   n=((l&m).bit_count()+2*((h&m).bit_count()&1))&3
   el|=(n&1)<<i;eh|=(n>>1)<<i
  return el,eh
 def project(self,b):return sum(((b&m).bit_count()&1)<<i for i,m in enumerate(self.masks))
 def smalladd(self,b):
  while b:
   i=(b&-b).bit_length()-1
   if i in self.small:b^=self.small[i]
   else:self.small[i]=b;return
 def add2(self,b):self.smalladd(self.project(b))
 def has2(self,b):
  b=self.project(b)
  while b:
   i=(b&-b).bit_length()-1
   if i in self.small:b^=self.small[i]
   else:return False
  return True
 def add(self,r):
  l=r[0];a,b=self.evaluate(r)
  self.add_encoded(l,a,b)
 def add_encoded(self,l,a,b):
  while l:
   i=l.bit_length()-1
   if i not in self.odd:
    self.odd[i]=(l,a,b);self.smalladd(a);return
   u,c,d=self.odd[i];l^=u;b^=d^(a&c);a^=c
  assert a==0
  self.smalladd(b)
 def evenrank(self):return self.base_rank+len(self.small)

H=[h for h in product(F,repeat=4) if dot(h[0],h[3],h[1],h[2])==1]; hi={h:i for i,h in enumerate(H)}
H[0],H[hi[I]]=H[hi[I]],H[0];hi={h:i for i,h in enumerate(H)}
hm=[[hi[mm(g,h)] for h in H] for g in H]
W=list(product(F,repeat=4));wi={w:i for i,w in enumerate(W)}
ha=[[wi[mv(g,w[:2])+mv(g,w[2:])] for w in W] for g in H]
def qm2(a,b):
 h,w=divmod(a,256);j,v=divmod(b,256);return 256*hm[h][j]+(w^ha[h][v])
def pow2(a,n):
 b=0
 for _ in range(n):b=qm2(b,a)
 return b
N=15360; k=3
s=[wi[(1,0,0,1)],256*hi[(0,1,1,1)],256*hi[(0,1,1,2)]]
assert [pow2(s[i],n) for i,n in enumerate([2,3,5])]==[0,0,0]
orders=[1 if i==0 else 2 if pow2(i,2)==0 else 4 if pow2(i,4)==0 else 0 for i in range(N)]
def good2(a):
 if a>=256:return False
 u,v,w,z=W[a];return dot(u,z,v,w)!=0
# BFS
Q=[0];words=[None]*N;words[0]=();tree=set();parent=[None]*N
for q in Q:
 for j,g in enumerate(s):
  r=qm2(q,g)
  if words[r] is None:words[r]=words[q]+(j,);Q.append(r);tree.add((q,j));parent[r]=(q,j)
assert len(Q)==N
E={e:i for i,e in enumerate((q,j) for q in Q for j in range(k) if (q,j) not in tree)}
R=len(E); edges=[[qm2(q,g) for g in s] for q in range(N)]
edgebit=[[1<<E[q,j] if (q,j) in E else 0 for j in range(k)] for q in range(N)]
M=FastMod4(); start=time.time()
def log(*args): print(round(time.time()-start,2),*args,flush=True)
def path(q,w):
 l=h=0
 for j in w:
  b=edgebit[q][j];h^=l&b;l^=b;q=edges[q][j]
 return q,(l,h)
def addv(a,b):
 l,h=a;u,v=b;return l^u,h^v^(l&u)
def powers(b,w,m):
 seen=set()
 for q in Q:
  if q in seen:continue
  a=(0,0);r=q;o=orders[b] or (3 if m==3 else 5)
  for _ in range(o):
   seen.add(r);r,v=path(r,w);a=addv(a,v)
  assert r==q and m%o==0
  if m//o==2:a=(0,a[0])
  M.add(a)
# all torsion relations
powers(s[1],(1,),3);powers(s[2],(2,),5)
target=path(0,(0,)*4)[1];assert target[0]==0
log('torsion',R,len(M.odd),M.evenrank())
# 2 coinvariants
for g in s:
 trans=[0]*N
 for q in Q[1:]:
  i,j=parent[q];trans[q]=trans[i]^edgebit[qm2(g,i)][j]
 for (q,j),e in E.items():
  M.add2((1<<e)^trans[q]^edgebit[qm2(g,q)][j]^trans[edges[q][j]])
 log('coinvariant',g,M.evenrank(),'killed',M.has2(target[1]))
 if M.has2(target[1]):
  log("KILLED by power/coinvariant relations");sys.exit(0)
M.freeze(R)
log('frozen even basis',len(M.masks))
M=LinearMod4(M)
# conjugacy representatives
inv=[pow2(g,n-1) for g,n in zip(s,[2,3,5])]
seen=set(); reps=[]
for b in Q:
 if b in seen or orders[b]==0 or good2(b) or b==0:continue
 cls=[b];seen.add(b)
 for q in cls:
  for g,h in zip(s,inv):
   v=qm2(qm2(g,q),h)
   if v not in seen:seen.add(v);cls.append(v)
 reps.append((b,len(cls)))
log('classes',len(reps),reps)
for b,sz in sorted(reps,key=lambda x:orders[x[0]]):
 powers(b,words[b],4)
 log('power',b,sz,orders[b],len(M.odd),M.evenrank(),'killed',M.has2(target[1]))
 if b==13121:break
 if M.has2(target[1]):
  log("KILLED by power/coinvariant relations");sys.exit(0)

start=time.time()
def log(*a):print(round(time.time()-start,2),*a,flush=True)
def sum4(a,b):
 l,h=a;u,v=b;return l^u,h^v^(l&u)
piv=sum(1<<i for i in M.odd);free=[i for i in range(R) if i not in M.odd];invE=list(E)
assert len(invE)==R
# canonical normal form of l, packed linear evaluations (a,b), mod initial relations
small=sorted(M.small.items())
def rem(b,sm=small):
 for i,r in sm:
  if (b>>i)&1:b^=r
 return b
def normal(l,a,b):
 while l&piv:
  i=(l&piv).bit_length()-1;u,c,d=M.odd[i]
  l^=u;b^=d^(a&c);a^=c
 return l,a,rem(b)
def raw(r):return normal(r[0],*M.evaluate(r))
def trans(g):
 p=[0]*N
 for q in Q[1:]:
  i,j=parent[q];p[q]=p[i]^edgebit[qm2(g,i)][j]
 return p
def cycle(g,p,i):
 q,j=invE[i];u=p[q];v=edgebit[qm2(g,q)][j];w=p[edges[q][j]]
 return sum4(sum4((u,0),(v,0)),(w,w))
# initial quotient generated by the free odd coordinates (Nakayama for Z4)
images={}
for g in s:
 p=trans(g);images[g]={i:raw(cycle(g,p,i)) for i in free};log('action',g,len(free))
def act(g,row):
 l,a,b=row;u,c,d=0,0,b^M.evaluate((l,0))[1]
 for i in bits(l):
  z,x,y=images[g][i];u^=z;d^=y^(c&x);c^=x
 return u,c,rem(d)
def bits(l):
 while l:
  b=l&-l;yield b.bit_length()-1;l^=b
# new submodule J, generated by norm images and closed under Q
J={};Jsmall=dict(M.small);queue=[]
def evenadd(b):
 while b:
  i=(b&-b).bit_length()-1
  if i in Jsmall:b^=Jsmall[i]
  else:Jsmall[i]=b;return
def insert(row):
 l,a,b=row
 while l:
  i=l.bit_length()-1
  if i not in J:
   row=l,a,b;J[i]=row;queue.append(row);evenadd(a);return
  u,c,d=J[i];l^=u;b^=d^(a&c);a^=c
 assert a==0;evenadd(b)
def killed():return rem(M.project(target[1]),sorted(Jsmall.items()))==0
# conjugacy representatives
inv=[pow2(g,n-1) for g,n in zip(s,[2,3,5])];seen=set();reps=[]
for b in Q:
 if b in seen or orders[b]!=4:continue
 cls=[b];seen.add(b)
 for q in cls:
  for g,h in zip(s,inv):
   v=qm2(qm2(g,q),h)
   if v not in seen:seen.add(v);cls.append(v)
 reps.append(b)
assert len(seen)==3600 and len(reps)==15
log('start norm',len(free),'target killed',killed())
for b in reps:
 shifts=[pow2(b,i) for i in range(1,4)];p=[trans(g) for g in shifts]
 for i in free:
  r=(1<<i,0)
  for g,pp in zip(shifts,p):r=sum4(r,cycle(g,pp,i))
  insert(raw(r))
  if killed():log('KILLED direct norms',b,len(J),len(Jsmall));sys.exit(0)
 for row in queue:
  for g in s:insert(act(g,row))
  if killed():log('KILLED norm closure',b,len(J),len(Jsmall),'target projection',M.project(target[1]),'even pivots',Jsmall);sys.exit(0)
 queue.clear()
 log('norm',b,len(J),len(Jsmall),'target killed',killed())
log('all norms complete','dim mod2',len(free)-len(J),'dim 2A',len(M.masks)-len(Jsmall),'target killed',killed())
