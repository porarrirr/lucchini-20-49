from itertools import product
from time import monotonic

def fm(a,b):
 c=(a if b&1 else 0)^((a<<1) if b&2 else 0)
 return c^7 if c&4 else c
def tr(a):return a^fm(a,a)
def det(u,v):return fm(u&3,v>>2)^fm(u>>2,v&3)
def mm(a,b):return tuple(fm(a[2*i],b[j])^fm(a[2*i+1],b[j+2]) for i in range(2) for j in range(2))
def act(h,w):
 a,b,c,d=h;r=0
 for j in (0,4):
  u,v=(w>>j)&3,(w>>(j+2))&3
  r|=(fm(a,u)^fm(b,v))<<j;r|=(fm(c,u)^fm(d,v))<<(j+2)
 return r
H=[h for h in product(range(4),repeat=4) if fm(h[0],h[3])^fm(h[1],h[2])==1]
e=(1,0,0,1); t=(1,1,0,1);gens=[(0,1,1,1),(0,1,1,2)]
def supp(x):
 while x:
  b=x&-x;yield b.bit_length()-1;x^=b

def lin(v,w):
 r=0
 for i in supp(w):r^=v[i]
 return r

def rank(rows):
 b={}
 for r in rows:
  while r:
   j=r.bit_length()-1
   if j not in b:b[j]=r;break
   r^=b[j]
 return len(b)
def delta(h):
 a,b,c,d=h;u=fm(b,a);v=fm(d,c)
 return fm(u,u)|(fm(v,v)<<2)
def scale(a,v):return fm(a,v&3)|(fm(a,v>>2)<<2)
def ell(h,w,a,b):
 v=act(h,w);d=delta(h)
 return tr(det(scale(a,d),v&15)^det(scale(b,d),v>>4))

def verify_cocycles():
 # symbolic value of ell_h on each of eight binary basis vectors;
 # the two generator values are arbitrary 16 unknowns.
 gval={g:[1<<(8*j+i) for i in range(8)] for j,g in enumerate(gens)}
 vals={e:[0]*8};queue=[e];relations=[]
 for h in queue:
  for g in gens:
   k=mm(h,g);v=[gval[g][i]^lin(vals[h],act(g,1<<i)) for i in range(8)]
   if k not in vals:vals[k]=v;queue.append(k)
   else:relations.extend(x^y for x,y in zip(v,vals[k]))
 assert len(queue)==60 and rank(relations)==4
 def enc(fn):return sum(fn(g,1<<i)<<(8*j+i) for j,g in enumerate(gens) for i in range(8))
 cob=[enc(lambda h,w,i=i: ((w^act(h,w))>>i)&1) for i in range(8)]
 extras=[enc(lambda h,w,a=a,b=b:ell(h,w,a,b)) for a,b in [(1,0),(2,0),(0,1),(0,2)]]
 assert rank(cob)==8 and rank(cob+extras)==12
 for x in cob+extras:assert all((x&r).bit_count()%2==0 for r in relations)
 for h in H:
  for g in H:
   for i in range(8):
    w=1<<i
    for a,b in [(1,0),(2,0),(0,1),(0,2)]:assert ell(mm(h,g),w,a,b)==ell(g,w,a,b)^ell(h,act(g,w),a,b)
 print('cocycle dimension 12; coboundary dimension 8; 16 reps',flush=True)

# Exact Z/4 row reduction, each coefficient is low bit + 2*high bit.
def add(u,v):
 a,b=u;c,d=v;return a^c,b^d^(a&c)
def neg(u):a,b=u;return a,b^a
def twice(u):return 0,u[0]
class Basis:
 def __init__(self):self.b={}
 def insert(self,u):
  a,b=u;changed=False
  while a or b:
   j=(a|b).bit_length()-1;bit=1<<j;v=self.b.get(j)
   if v is None:
    if a&bit:self.b[j]=(a,b^a if b&bit else b);return True
    self.b[j]=(a,b);changed=True;break # double of even row zero
   c,d=v
   if c&bit:
    if a&bit:
     if not b&bit:d^=c
    else:c,d=0,c
    a,b=add((a,b),(c,d))
   elif not a&bit:a,b=add((a,b),(c,d))
   else:
    if b&bit:b^=a
    self.b[j]=(a,b);changed=True;a,b=c,d^a
  return changed
 def reduce(self,u):
  a,b=u
  while a or b:
   j=(a|b).bit_length()-1;bit=1<<j;v=self.b.get(j)
   if v is None:return a,b
   c,d=v
   if c&bit:
    if a&bit:
     if not b&bit:d^=c
    else:c,d=0,c
    a,b=add((a,b),(c,d))
   elif not a&bit:a,b=add((a,b),(c,d))
   else:return a,b
  return 0,0

def run(a,b,eps,f=1):
 p=512
 def alpha(h,w):return act(h,w&255)|(((w>>8)^ell(h,w&255,a,b))<<8)
 ha=[alpha(t,w) for w in range(p)]
 def mul(g,k):
  i,j=g//p,k//p;x,y=g%p,k%p;v=ha[y] if i else y;w=x&255
  return (w^(v&255))|(((x>>8)^(v>>8)^(f*tr(det(w&15,(v>>4)&15)))^(eps*i*j))<<8)|((i^j)*p)
 B=Basis();n=0
 for g in range(p,2*p):
  gg=mul(g,g)
  if gg==0 or g>mul(gg,g):continue
  assert mul(gg,gg)==0
  n+=1
  for x in range(p):
   z=mul(gg,x)
   if x<z:B.insert(((1<<x)^(1<<mul(g,x))^(1<<z)^(1<<mul(g,z)),0))
 C=Basis();L=[r for j,r in B.b.items() if j<p]
 target=(1^(1<<256),1<<256)
 for h in H:
  perm=[alpha(h,w) for w in range(p)]
  def trans(v):return sum(1<<perm[i] for i in supp(v))
  for u,v in L:C.insert((trans(u),trans(v)))
  if C.reduce(target)==(0,0):break
 ok=C.reduce(target)==(0,0)
 print(a,b,eps,f,'local',n,len(B.b),len(L),'global',len(C.b),'KILLED' if ok else 'not certified',flush=True)
 return ok
if __name__=='__main__':
 verify_cocycles()
 for a,b,eps in product(range(4),range(4),range(2)):run(a,b,eps)
