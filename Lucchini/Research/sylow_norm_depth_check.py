"""Exact GF(2) norm and tensor Sylow filtration; no external packages."""
from itertools import product
import os
LOW = bool(os.getenv("LOW_PIVOT"))
M=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2)); O=(0,0,0,0); I=(1,0,0,1)
def plus(a,b):return tuple(x^y for x,y in zip(a,b))
def pack(w):
 a,b,c,d=w;return 1|(a<<1)|(b<<3)|(c<<5)|(d<<7)|(M[a][c]<<9)|((M[a][d]^M[b][c])<<11)|(M[b][d]<<13)
def det(w):a,b,c,d=w;return M[a][d]^M[b][c]
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def xor(xs):
 x=0
 for a in xs:x^=a
 return x
def act(v,m):return xor(m[i] for i in bits(v))
W=list(product(range(4),repeat=4)); G=[tuple(a if j==i else 0 for j in range(4)) for i in range(4) for a in (1,2)]
wb=[[O]]+[[O,g] for g in G]
for i,j in ((0,2),(0,3),(1,3)):
 for a in (1,2):
  u=tuple(a if k==i else 0 for k in range(4));v=tuple(1 if k==j else 0 for k in range(4));wb.append([O,u,v,plus(u,v)])
assert [xor(map(pack,b)) for b in wb]==[1<<i for i in range(15)]
class Rows:
 def __init__(self):self.b={};self.todo=[]
 def add(self,v):
  while v:
   j=(v&-v).bit_length()-1 if LOW else v.bit_length()-1
   if j not in self.b:self.b[j]=v;self.todo.append(v);return
   v^=self.b[j]
 def rem(self,v):
  r=0
  while v:
   j=(v&-v).bit_length()-1 if LOW else v.bit_length()-1
   if j in self.b:v^=self.b[j]
   else:r|=1<<j;v^=1<<j
  return r
def mat(a,b):return tuple(M[a[2*i]][b[j]]^M[a[2*i+1]][b[j+2]] for i in range(2) for j in range(2))
def mul(a,b):return (plus(a[0],mat(a[1],b[0])),mat(a[1],b[1]))
H=[I]+[h for h in W if h!=I and det(h)==1];hi={h:i for i,h in enumerate(H)}
Q=list(product(W,H));E=(O,I);gens=[(I,I),(O,(0,1,1,1)),(O,(0,1,1,2))]
def vec(q):return pack(q[0])<<(15*hi[q[1]])
bs=[[(w,h) for w in b] for h in H for b in wb]
rm=[]
for g in gens:rm.extend([[xor(vec(mul(g,q)) for q in b) for b in bs],[xor(vec(mul(q,g)) for q in b) for b in bs]])
# Confirm compressed basis is the quotient by all same-line products,
# and verify every full-group left and right generator action.
for a,b in [(1,t) for t in range(4)]+[(0,1)]:
 line=[(M[a][c],M[a][d],M[b][c],M[b][d]) for c,d in product(range(4),repeat=2)]
 for u,v in product(line,repeat=2):assert pack(O)^pack(u)^pack(v)^pack(plus(u,v))==0
seen={E};queue=[E]
for q in queue:
 for g in gens:
  t=mul(q,g)
  if t not in seen:seen.add(t);queue.append(t)
assert len(seen)==len(Q)==15360
for q in Q:
 for i,g in enumerate(gens):
  assert act(vec(q),rm[2*i])==vec(mul(g,q))
  assert act(vec(q),rm[2*i+1])==vec(mul(q,g))
R=Rows();bad=[];good=[]
for q in Q:
 q2=mul(q,q);q3=mul(q,q2)
 if mul(q2,q2)!=E:continue
 if q[1]==I and det(q[0]):good.append(q);continue
 bad.append(q);R.add(vec(E)^vec(q)^vec(q2)^vec(q3))
assert len(bad)==3916 and len(good)==180
for v in R.todo:
 for m in rm:R.add(act(v,m))
free=[i for i in range(900) if i not in R.b];n=len(free);assert n==82
fi={i:j for j,i in enumerate(free)}
def coord(v):return sum(1<<fi[i] for i in bits(R.rem(v)))
# left multiplication by P generators, since it computes J^k R
pgens=[(g,I) for g in G]+[(O,(1,a,0,1)) for a in (1,2)]
L=[[coord(xor(vec(mul(g,q)) for q in bs[i]))^(1<<j) for j,i in enumerate(free)] for g in pgens]
# all left and right maps? check quotient action by direct group element
for g,m in zip(pgens,L):
 for q in Q:assert act(coord(vec(q)),m)==coord(vec(mul(g,q)))^coord(vec(q))
V=[1<<i for i in range(n)];dims=[n]
while V:
 B=Rows()
 for v in V:
  for m in L:B.add(act(v,m))
 V=B.todo;dims.append(len(V))
assert dims==[82,67,33,2,0]
print('P filtration',dims)
# Compute quotient imposing J_W^2 on R (for C, V)
B=Rows()
for a,b in product(L[:8],repeat=2):
 for i in range(n):B.add(act(act(1<<i,b),a))
# close under Q left action (J_W^2 normal ideal) check
assert len(B.b)==2
print('J_W^2 R',len(B.b))
V=[1<<i for i in range(n) if i not in B.b];dims=[len(V)]
while V:
 T=Rows()
 for v in V:
  for m in L:T.add(B.rem(act(v,m)))
 V=T.todo;dims.append(len(V))
assert dims==[80,65,31,0]
print('P filtration mod J_W²',dims)
# tensor mixed relations, right multiplication maps
rq={q:coord(vec(q)) for q in Q}; rmaps=[[coord(a[i]) for i in free] for a in rm[1::2]]
for q in Q:
 for g,m in zip(gens,rmaps):assert act(rq[q],m)==rq[mul(q,g)]
def tensor(a,b):return xor(b<<(i*n) for i in bits(a))
D=Rows();e=rq[E]
for q in bad:
 q2=mul(q,q);q3=mul(q,q2);p=[e,rq[q],rq[q2],rq[q3]]
 D.add(xor(tensor(p[i],p[j]) for i in range(4) for j in range(i+1,4)))
 D.add(xor(tensor(x,x) for x in p))
mask=(1<<n)-1
lookup=[]
for m in rmaps:
 lookup.append([[act(v<<k,m) for v in range(1<<min(8,n-k))] for k in range(0,n,8)])
def ar(v,tab):
 r=0
 for t in tab:
  r^=t[v&((1<<(len(t).bit_length()-1))-1)];v>>=8
  if not v:break
 return r
def first(v,m):
 r=0;i=0
 while v:
  a=v&mask;v>>=n
  if a:r^=tensor(m[i],a)
  i+=1
 return r
def second(v,t):
 r=0;i=0
 while v:
  a=v&mask;v>>=n
  if a:r|=ar(a,t)<<(n*i)
  i+=1
 return r
for v in D.todo:
 for m,t in zip(rmaps,lookup):D.add(first(v,m));D.add(second(v,t))
assert len(D.b)==6500
# diagonal left action of P on tensor quotient; verify mixed space stability via generators? left simultaneous Q action follows conjugation invariance and right multiplication.
Lfull=[[x^(1<<j) for j,x in enumerate(m)] for m in L]
Ttab=[[[act(v<<k,m) for v in range(1<<min(8,n-k))] for k in range(0,n,8)] for m in Lfull]
def diag(v,i):return second(first(v,Lfull[i]),Ttab[i])
V=[1<<i for i in range(n*n) if i not in D.b];dims=[len(V)]
while V:
 B=Rows()
 for v in V:
  for i in range(10):B.add(D.rem(diag(v,i)^v))
 V=B.todo;dims.append(len(V))
assert dims==[224,122,51,0]
print('tensor P filtration',dims)
# more refined: [K, P] on first slot + action on C, etc
