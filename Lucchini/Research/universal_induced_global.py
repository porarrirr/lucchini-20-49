"""Global universal induced-cover test; use only a locally generated pickle."""
from universal_local_adaptive import *
from itertools import product
from functools import lru_cache
import sys
P,reps,c4,c2=pickle.load(open(sys.argv[1] if len(sys.argv)>1 else 'local_exact_adaptive.pkl','rb'));dim=c4+c2;mask=(1<<dim)-1
E=[[P[j] if j>=0 else (0,0) for j in e] for e in edge]
@lru_cache(None)
def paths(t):
 p=[(0,0)]*T
 for x,i,y in tree:p[y]=add(p[x],E[int(right[t,x])][i])
 return p
@lru_cache(None)
def actions(t):
 p=paths(t)
 def shifted(j):
  x,i,y=edges[j];return add(add(p[x],E[int(right[t,x])][i]),neg(p[y]))
 out=[]
 for a,b in reps:
  v=(0,0)
  for j in bitindices(a):v=add(v,shifted(j))
  for j in bitindices(b):v=add(v,(0,shifted(j)[0]))
  out.append(v)
 assert all(not v[0] for v in out[c4:])
 return out
f=lambda a,b:int(tab[a,b]);I=(1,0,0,1)
def mm(A,B):
 a,b,c,d=A;e,f_,g,h=B
 return (f(a,e)^f(b,g),f(a,f_)^f(b,h),f(c,e)^f(d,g),f(c,f_)^f(d,h))
H=[h for h in product(range(4),repeat=4) if f(h[0],h[3])^f(h[1],h[2])==1]
U=[(1,u,0,1) for u in range(4)]
cosets=[];decomp={}
for h in [I]+H:
 if h not in decomp:
  j=len(cosets);cosets.append(h)
  for u in range(4):decomp[mm(U[u],h)]=(u,j)
assert len(cosets)==15

def act(h,v):
 a,b,c,d=h;e,g,j,k=[(v>>(2*i))&3 for i in range(4)]
 return (f(a,e)^f(b,g))|((f(c,e)^f(d,g))<<2)|((f(a,j)^f(b,k))<<4)|((f(c,j)^f(d,k))<<6)
def qmul(q,r):return (q[0]^act(q[1],r[0]),mm(q[1],r[1]))
def decompose(q):
 v,h=q;out=[]
 for r in cosets:
  u,j=decomp[mm(r,h)];out.append((act(r,v)|(u<<8),j))
 return out

def ref_fourth(q):
 de=decompose(q);z=0
 for i in range(15):
  j=i;t=0;v=(0,0)
  for _ in range(4):
   u,j=de[j];v=add(v,paths(t)[u]);t=int(right[t,u])
  assert t==0 and j==i and not v[0],(q,i,v)
  z|=v[1]<<(i*dim)
 return z
h0=U[1]
for h1 in H:
 seen={I};todo=deque([I])
 while todo:
  h=todo.popleft()
  for g in (h0,h1):
   z=mm(h,g)
   if z not in seen:seen.add(z);todo.append(z)
 if len(seen)==60:break
else:raise RuntimeError('no pair')
w=(65,I);global_gens=[w,(0,h0),(0,h1)]
seen={(0,I)};todo=deque(seen)
while todo:
 q=todo.popleft()
 for g in global_gens:
  r=qmul(q,g)
  if r not in seen:seen.add(r);todo.append(r)
assert len(seen)==15360
basis={};queue=deque();nr=0
def pivot(v):return (v&-v).bit_length()-1 if '--low-pivot' in sys.argv else v.bit_length()-1
def ins(v):
 global nr
 nr+=1
 while v:
  j=pivot(v)
  if j not in basis:basis[j]=v;queue.append(v);return
  v^=basis[j]
def reduce(v):
 while v:
  j=pivot(v)
  if j not in basis:return v
  v^=basis[j]
 return 0
start=monotonic();target=ref_fourth(w);assert target
print('universal local K C4',c4,'C2',c2,'global Omega1 dimension',15*dim,'target blocks',sum(bool((target>>(i*dim))&mask) for i in range(15)),flush=True)
for b,c in product(range(4),repeat=2):
 q=(b<<2|c<<6,h0);ins(ref_fourth(q));powers=[(0,I)]
 for _ in range(3):powers.append(qmul(powers[-1],q))
 ds=[decompose(r) for r in powers]
 for j in range(15):
  pieces={}
  for de in ds:
   for i,(t,k) in enumerate(de):
    if k==j:pieces.setdefault(i,[]).append(actions(t))
  for l in range(dim):
   z=0
   for i,ac in pieces.items():
    v=(0,0)
    for A in ac:v=add(v,A[l])
    assert not v[0],(q,j,l,i,v)
    z|=v[1]<<(i*dim)
   ins(z)
 print('seed',b,c,'rank',len(basis),'survives',bool(reduce(target)),'seconds',monotonic()-start,flush=True)
 if not reduce(target):break
trans=[]
for g in global_gens:
 cols=[0]*(15*dim)
 for i,(t,j) in enumerate(decompose(g)):
  A=actions(t)
  for l in range(dim):cols[j*dim+l]|=(A[l][0] if l<c4 else A[l][1])<<(i*dim)
 trans.append(cols)
while queue and reduce(target):
 z=queue.popleft()
 for cols in trans:
  r=0
  for j in bitindices(z):r^=cols[j]
  ins(r)
 if nr%3000<3:print('closure rank',len(basis),'pending',len(queue),'rows',nr,'seconds',monotonic()-start,flush=True)
print('GLOBAL UNIVERSAL induced route', 'SURVIVES' if reduce(target) else 'KILLED','rank',len(basis),'rows',nr,'pending',len(queue),'seconds',monotonic()-start,flush=True)
