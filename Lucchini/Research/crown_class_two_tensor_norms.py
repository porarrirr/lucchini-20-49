"""Exact crown tensor norm/mixed relations, Python standard library only."""
import os
from itertools import product
M=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2));O=(0,0,0,0)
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
W=list(product(range(4),repeat=4));e=pack(O);n=15
G=[tuple(a if j==i else 0 for j in range(4)) for i in range(4) for a in (1,2)]
lines=[[(M[a][c],M[a][d],M[b][c],M[b][d]) for c,d in product(range(4),repeat=2)] for a,b in [(1,t) for t in range(4)]+[(0,1)]]
wb=[[O]]+[[O,g] for g in G]
for i,j in ((0,2),(0,3),(1,3)):
 for a in (1,2):
  u=tuple(a if k==i else 0 for k in range(4));v=tuple(1 if k==j else 0 for k in range(4));wb.append([O,u,v,plus(u,v)])
assert [xor(map(pack,b)) for b in wb]==[1<<i for i in range(n)]
for L in lines:
 for u,v in product(L,repeat=2):assert pack(O)^pack(u)^pack(v)^pack(plus(u,v))==0
maps=[[xor(pack(plus(g,w)) for w in b) for b in wb] for g in G]
def act(v,m):return xor(m[i] for i in bits(v))
for w in W:
 for g,m in zip(G,maps):assert act(pack(w),m)==pack(plus(w,g))
def T(a,b):return xor(b<<(n*i) for i in bits(a))
class Rows:
 def __init__(self):self.b={};self.todo=[]
 def add(self,v):
  while v:
   j=(v&-v).bit_length()-1 if os.getenv("LOW_PIVOT") else v.bit_length()-1
   if j not in self.b:self.b[j]=v;self.todo.append(v);return
   v^=self.b[j]
 def rem(self,v):
  r=0
  while v:
   j=(v&-v).bit_length()-1 if os.getenv("LOW_PIVOT") else v.bit_length()-1
   if j in self.b:v^=self.b[j]
   else:r|=1<<j;v^=1<<j
  return r
B=Rows()
for w in W:
 if not det(w):B.add(T(pack(w)^e,pack(w)^e))
# Same-line augmentation products on the output of b.
for L in lines:
 for u,v in product(L,repeat=2):B.add(T(pack(plus(u,v)),pack(plus(u,v)))^T(pack(u),pack(u))^T(pack(v),pack(v))^T(e,e))
for x in B.todo:
 for m in maps:
  B.add(xor(T(m[i//n],1<<(i%n)) for i in bits(x)))
  B.add(xor(T(1<<(i//n),m[i%n]) for i in bits(x)))
assert len(B.b)==166
print('W-only rank',len(B.b),'quotient',n*n-len(B.b))
for k,l in [(1,1),(2,1),(2,2),(2,0),(1,0)]:
 a=range(9,15) if k==2 else range(1,15) if k==1 else range(15)
 b=range(9,15) if l==2 else range(1,15) if l==1 else range(15)
 print(k,l,'zero',sum(not B.rem(T(1<<i,1<<j)) for i,j in product(a,b)),'of',len(a)*len(b))
assert all(B.rem(T(pack(w)^e,pack(w)^e)) for w in W if det(w))
print('good mixed zero',sum(not B.rem(T(pack(w)^e,pack(w)^e)) for w in W if det(w)))
# Find bidegree leading quotient dimension for (2,2).
C=Rows()
for i,j in product(range(9,15),repeat=2):C.add(B.rem(T(1<<i,1<<j)))
print('degree 2,2 residual rank',len(C.b))
# Diagonal action on the residual output, on seed 1 tensor 1.
D=Rows()
for a,b in product(G,repeat=2):
 row=xor(T(pack(w),pack(w)) for w in [O,a,b,plus(a,b)]);D.add(B.rem(row))
print('diagonal degree 2 residual rank',len(D.b))

from time import monotonic
I=(1,0,0,1)
def mat(a,b):return tuple(M[a[2*i]][b[j]]^M[a[2*i+1]][b[j+2]] for i in range(2) for j in range(2))
def mul(a,b):return (plus(a[0],mat(a[1],b[0])),mat(a[1],b[1]))
H=[I]+[h for h in W if h!=I and det(h)==1];hi={h:i for i,h in enumerate(H)}
Q=list(product(W,H));E=(O,I);gens=[(I,I),(O,(0,1,1,1)),(O,(0,1,1,2))]
seen={E};queue=[E]
for q in queue:
 for g in gens:
  t=mul(q,g)
  if t not in seen:seen.add(t);queue.append(t)
assert len(seen)==len(Q)==15360
def vec(q):return pack(q[0])<<(15*hi[q[1]])
bs=[[(w,h) for w in b] for h in H for b in wb]
rm=[]
for g in gens:rm.extend([[xor(vec(mul(g,q)) for q in b) for b in bs],[xor(vec(mul(q,g)) for q in b) for b in bs]])
for q in Q:
 for i,g in enumerate(gens):assert act(vec(q),rm[2*i])==vec(mul(g,q)) and act(vec(q),rm[2*i+1])==vec(mul(q,g))
R=Rows();bad=[];good=[]
for q in Q:
 q2=mul(q,q);q3=mul(q,q2)
 if mul(q2,q2)!=E:continue
 if q[1]==I and det(q[0]):good.append(q);continue
 bad.append((q,q2,q3));R.add(vec(E)^vec(q)^vec(q2)^vec(q3))
assert len(bad)==3916 and len(good)==180
for v in R.todo:
 for m in rm:R.add(act(v,m))
free=[i for i in range(900) if i not in R.b];n=len(free);assert n==82
fi={i:j for j,i in enumerate(free)}
def coord(v):return sum(1<<fi[i] for i in bits(R.rem(v)))
rq={q:coord(vec(q)) for q in Q}
rmaps=[[coord(a[i]) for i in free] for a in rm[1::2]]
for q in Q:
 for g,m in zip(gens,rmaps):assert act(rq[q],m)==rq[mul(q,g)]
print('global norm ring dim',n,flush=True)
def tensor(a,b):return xor(b<<(i*n) for i in bits(a))
B=Rows();e=rq[E]
for q,q2,q3 in bad:
 p=[e,rq[q],rq[q2],rq[q3]]
 B.add(xor(tensor(p[i],p[j]) for i in range(4) for j in range(i+1,4)))
 B.add(xor(tensor(x,x) for x in p))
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
print('initial tensor rows',len(B.b),flush=True);start=monotonic()
for i,v in enumerate(B.todo):
 for m,t in zip(rmaps,lookup):B.add(first(v,m));B.add(second(v,t))
 if i%1000==0:print('progress',i,len(B.b),round(monotonic()-start,2),flush=True)
assert len(B.b)==6500
print('tensor quotient',n*n-len(B.b),'seconds',round(monotonic()-start,2),flush=True)
print('good mixed rows zero',sum(B.rem(tensor(rq[q]^e,rq[q]^e))==0 for q in good),'/',len(good))
print('W diagonal differences zero',sum(B.rem(tensor(rq[q],rq[q])^tensor(e,e))==0 for q in Q if q[1]==I),'/256')
wgens=[(g,I) for g in G]
print('first-second W augmentation products zero',sum(B.rem(tensor(rq[a]^e,rq[b]^e))==0 for a,b in product(wgens,repeat=2)),'/64')
print('first factor W augmentation squares zero',sum(B.rem(tensor(rq[mul(a,b)]^rq[a]^rq[b]^e,e))==0 for a,b in product(wgens,repeat=2)),'/64')
# Additional consequences on the actual commutator output.
assert all(not B.rem(tensor(rq[q]^e,rq[q]^e)) for q in good)
assert all(not B.rem(tensor(rq[mul(a,b)]^rq[a]^rq[b]^e,e)) for a,b in product(wgens,repeat=2))
assert all(not B.rem(tensor(e,rq[mul(a,b)]^rq[a]^rq[b]^e)) for a,b in product(wgens,repeat=2))
assert all(not B.rem(xor(tensor(rq[w],rq[w]) for w in [E,a,b,mul(a,b)])) for a,b in product(wgens,repeat=2))
print('PASS 180 good mixed; 128 two-slot quadratic action; 64 output quadratic action')

# Diagonal-generator alternating quotient: impose b(a,a)=0 and symmetry.
for i in range(n):
 B.add(tensor(1<<i,1<<i))
 for j in range(i):B.add(tensor(1<<i,1<<j)^tensor(1<<j,1<<i))
print('alternating same-generator quotient',n*n-len(B.b))
