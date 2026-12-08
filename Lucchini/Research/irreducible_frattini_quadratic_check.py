from itertools import product

def fm(a,b):
 c=(a if b&1 else 0)^((a<<1) if b&2 else 0)
 return c^7 if c&4 else c

def det(u,v): return fm(u&3,v>>2)^fm(u>>2,v&3)
def act(h,w,n=2):
 a,b,c,d=h;r=0
 for j in range(0,4*n,4):
  u,v=(w>>j)&3,(w>>(j+2))&3
  r|=(fm(a,u)^fm(b,v))<<j;r|=(fm(c,u)^fm(d,v))<<(j+2)
 return r

def bits(x):
 while x:
  b=x&-x;yield b.bit_length()-1;x^=b

def mons(n):return [(i,j) for i in range(n) for j in range(i,n)]
def feat(x,n):return sum(1<<t for t,(i,j) in enumerate(mons(n)) if (x>>i)&1 and (x>>j)&1)
def nullspace(rows,n):
 B={}
 for x in rows:
  while x:
   j=x.bit_length()-1
   if j in B:x^=B[j]
   else:B[j]=x;break
 out=[]
 for i in range(n):
  if i in B:continue
  x=1<<i
  for j,r in sorted(B.items()):
   if (x&r).bit_count()%2:x|=1<<j
  out.append(x)
 assert all(all((x&r).bit_count()%2==0 for r in rows) for x in out)
 return out

def stein(h,x):
 # Hermitian 2x2 matrices over F4 [[a,b],[b^2,d]], a,d in F2; X -> h X h^{(2)T}
 a,b,c,d=h;u=x&1;v=(x>>1)&3;z=x>>3
 def herm(r,s,t,k):return fm(fm(r,u)^fm(s,fm(v,v)),fm(t,t))^fm(fm(r,v)^fm(s,z),fm(k,k))
 uu=herm(a,b,a,b);vv=herm(a,b,c,d);zz=herm(c,d,c,d)
 assert uu in (0,1) and zz in (0,1)
 return uu|(vv<<1)|(zz<<3)

gens=[(0,1,1,1),(0,1,1,2)]

def compute(target, expected):
 n=8;d=4; k=len(mons(n));mask=(1<<k)-1
 rows=[]
 for h in gens:
  for i,j in mons(n):
   x=(1<<i)|(1<<j);f=feat(x,n);g=feat(act(h,x),n)
   for t in range(d):
    r=g<<(k*t)
    for s in range(d):
     if target(h,1<<s)>>t&1:r^=f<<(k*s)
    rows.append(r)
 basis=nullspace(rows,k*d)
 assert len(basis)==4
 print('dim',len(basis))
 def value(x,q):
  return sum(((feat(x,n)&(q>>(k*t))).bit_count()%2)<<t for t in range(d))
 for q in basis:
  for h in gens:
   for x in range(256):assert value(act(h,x),q)==target(h,value(x,q))
 bad=[x for x in range(256) if det(x&15,x>>4)==0]; good=[x for x in range(256) if x not in bad]
 count=0;examples=[]
 for c in range(1<<len(basis)):
  q=0
  for i in bits(c):q^=basis[i]
  badvals={value(x,q) for x in bad};goodvals={value(x,q) for x in good}
  fs=nullspace([feat(x,d) for x in badvals],len(mons(d)))
  if any((f&feat(x,d)).bit_count()%2 for f in fs for x in goodvals):
   count+=1
   if len(examples)<3:examples.append((c,badvals,goodvals,fs))
 assert count==expected
 print('counterexamples',count,'of',1<<len(basis),examples[:1])

if __name__=='__main__':
 def mm(h,g):
  return tuple(fm(h[2*i],g[j])^fm(h[2*i+1],g[j+2]) for i in range(2) for j in range(2))
 H={(1,0,0,1)}; todo=list(H)
 for h in todo:
  for g in gens:
   a=mm(h,g)
   if a not in H:H.add(a);todo.append(a)
 assert len(H)==60 and all(fm(h[0],h[3])^fm(h[1],h[2])==1 for h in H)
 compute(lambda h,x:act(h,x,1),0);compute(stein,10)
 def herm_square(u):
  a,b=u&3,u>>2
  return fm(a,fm(a,a))|(fm(a,fm(b,b))<<1)|(fm(b,fm(b,b))<<3)
 def herm_det(x):
  b=(x>>1)&3
  return ((x&1)*(x>>3))^fm(b,fm(b,b))
 for w in range(256):
  q=herm_square(w&15)^herm_square(w>>4)
  assert herm_det(q)==(det(w&15,w>>4)!=0)
  for h in H:assert herm_square(act(h,w,1))==stein(h,herm_square(w&15))
 print('Hermitian witness: all 256 matrices; 15360 action checks')
