"""Exact Z/4 Schreier cycle module and odd-index induction for SL2(4) crown."""
from collections import deque
from functools import lru_cache
from itertools import product
from time import perf_counter

def mul(a,b):
 r=0
 while b:
  if b&1:r^=a
  b>>=1;a<<=1
  if a&4:a^=7
 return r
def det(u,v):return mul(u&3,v>>2)^mul(u>>2,v&3)
def bits(x):
 while x:
  b=x&-x;yield b.bit_length()-1;x^=b

def plus(a,b):
 x,y=a;u,v=b;return x^u,y^v^(x&u)
def neg(a):return a[0],a[1]^a[0]
def twice(a):return 0,a[0]
Z=(0,0)
class Z4Basis:
 def __init__(self):self.u={};self.v={};self.um=0;self.vm=0
 def low_reduce(self,a):
  x,y=a
  while z:=x&self.um:
   i=z.bit_length()-1;u,v=self.u[i]
   y^=v^(x&u)^(0 if y>>i&1 else u);x^=u
  return x,y
 def high_reduce(self,y):
  while z:=y&self.vm:y^=self.v[z.bit_length()-1]
  return y
 def reduce(self,a):
  x,y=self.low_reduce(a);return x,self.high_reduce(y)
 def add_even(self,y):
  y=self.high_reduce(y)
  if not y:return False
  i=y.bit_length()-1;self.v[i]=y;self.vm|=1<<i;return True
 def add(self,a):
  x,y=self.low_reduce(a)
  if x:
   i=x.bit_length()-1
   if y>>i&1:y^=x
   self.u[i]=(x,y);self.um|=1<<i;self.add_even(x);return True
  return self.add_even(y)
 def ranks(self):return len(self.u),len(self.v)

def permute(v,perm):
 x,y=v;u=w=0
 for i in bits(x):u^=1<<perm[i]
 for i in bits(y):w^=1<<perm[i]
 return u,w

def local():
 t0=perf_counter();n=256;N=4*n;d=6
 def act(u,t):return ((u&3)^mul(t,u>>2))|(u&12)
 def smul(x,y):
  t=x//n;p=y&(n-1)
  return ((x&255)^act(p&15,t)^(act(p>>4,t)<<4))|((x^y)&~255)
 gens=[4,8,64,128,n,2*n]
 nxt=[[smul(x,g) for g in gens] for x in range(N)]
 words=[None]*N;words[0]=();paths=[Z]*N;tree=0;todo=deque([0])
 while todo:
  x=todo.popleft()
  for j,y in enumerate(nxt[x]):
   if words[y] is None:
    e=1<<(d*x+j);tree|=e;words[y]=words[x]+(j,);paths[y]=plus(paths[x],(e,0));todo.append(y)
 assert all(w is not None for w in words)
 mask=((1<<(d*N))-1)^tree;assert mask.bit_count()==5121
 def isgood(x):return x<n and det(x&15,x>>4)!=0
 good=[x for x in range(N) if isgood(x)];bad=[x for x in range(N) if not isgood(x)]
 def loop4(g):
  v=Z;x=0
  for j in words[g]*4:v=plus(v,(1<<(d*x+j),0));x=nxt[x][j]
  assert x==0;return v
 @lru_cache(None)
 def perm(g):return [d*smul(g,x)+j for x in range(N) for j in range(d)]
 perms=[perm(g) for g in gens]
 B=Z4Basis();todo=deque()
 def add(v):
  if B.add((v[0]&mask,v[1]&mask)):todo.append(v)
 def close():
  while todo:
   v=todo.popleft()
   for p in perms:add(permute(v,p))
 for g in bad:add(loop4(g))
 close();print('local loop ranks',B.ranks(),'time',perf_counter()-t0,flush=True)
 # All non-unit-pivot fundamental cycles generate the quotient.
 def cycle(i):
  x,j=divmod(i,d);return plus(plus(paths[x],(1<<i,0)),neg(paths[nxt[x][j]]))
 cyc=[cycle(i) for i in bits(mask&~B.um)]
 # Conjugacy reps; all chosen generators are involutions.
 left=set(bad);reps=[]
 while left:
  g=min(left);reps.append(g);left.remove(g);todo2=deque([g])
  while todo2:
   x=todo2.popleft()
   for z in gens:
    y=smul(z,smul(x,z))
    if y in left:left.remove(y);todo2.append(y)
 print('local norm reps',len(reps),'generators',len(cyc),flush=True)
 for g in reps:
  if not g:continue
  g2=smul(g,g);g3=smul(g,g2)
  p=perm(g)
  if g2==0:
   for v in cyc:add(twice(plus(v,permute(v,p))))
  else:
   p2=perm(g2);p3=perm(g3)
   for v in cyc:add(plus(plus(v,permute(v,p)),plus(permute(v,p2),permute(v,p3))))
 close();print('local final ranks',B.ranks(),'time',perf_counter()-t0,flush=True)
 surv=[g for g in good if B.reduce(tuple(x&mask for x in loop4(g)))!=Z]
 print('local good survivors',len(surv),'/',len(good),flush=True)
 if not surv:return
 # raw generators indexed by non-unit-pivot edges; residual even relations.
 keep=list(bits(mask&~B.um));k=len(keep);index={i:j for j,i in enumerate(keep)}
 def compress(v):
  r=0
  for i in bits(v):r|=1<<index[i]
  return r
 @lru_cache(None)
 def unit(i):
  x,y=B.reduce((1<<i,0));return compress(x),compress(y)
 def coord(v):
  # Only defined on cycles; discard spanning tree then reduce.
  x,y=v;out=Z
  for i in bits(x&mask):out=plus(out,unit(i))
  for i in bits(y&mask):out=plus(out,twice(unit(i)))
  # Normalize high bits again after carries, using precomputed even reductions.
  u,w=out
  w0=0
  for j in bits(w):w0^=compress(B.high_reduce(1<<keep[j]))
  return u,w0
 evens=[]
 for j,i in enumerate(keep):
  if B.vm>>i&1:evens.append((0,(1<<j)^compress(B.high_reduce(1<<i))))
 assert len(evens)==len(B.v)-len(B.u)
 # Every canonical raw vector has low bits only in keep, high only in non-V pivots.
 print('local kernel Z4 factors',mask.bit_count()-len(B.v),'Z2 factors',len(evens),'raw width',k,flush=True)
 global_test(n,smul,paths,[cycle(i) for i in keep],coord,perm,evens,gens,reps,good)

def global_test(n,smul,paths,cb,coord,perm,evens,sgens,reps,good):
 t0=perf_counter();k=len(cb);mask=(1<<k)-1
 H=[(a,b,c,d) for a,b,c,d in product(range(4),repeat=4) if mul(a,d)^mul(b,c)==1]
 one=H.index((1,0,0,1));idx={h:i for i,h in enumerate(H)}
 def hm(a,b):
  x,y,z,w=H[a];r,s,t,u=H[b]
  return idx[(mul(x,r)^mul(y,t),mul(x,s)^mul(y,u),mul(z,r)^mul(w,t),mul(z,s)^mul(w,u))]
 hmats=[[hm(a,b) for b in range(60)] for a in range(60)]
 inv=[hmats[a].index(one) for a in range(60)]
 T=[idx[(1,t,0,1)] for t in range(4)];tidx={h:t for t,h in enumerate(T)}
 rs=[];lookup={}
 for h in [one]+list(range(60)):
  if h in lookup:continue
  i=len(rs);rs.append(h)
  for t in T:lookup[hmats[h][t]]=i
 assert len(rs)==15
 def hv(h,v):
  a,b,c,d=H[h];x=v&3;y=v>>2
  return (mul(a,x)^mul(b,y))|((mul(c,x)^mul(d,y))<<2)
 hact=[[hv(h,p&15)|(hv(h,p>>4)<<4) for p in range(n)] for h in range(60)]
 def label(p,h,i):
  hr=hmats[h][rs[i]];j=lookup[hr];ri=inv[rs[j]]
  return j,hact[ri][p]+n*tidx[hmats[ri][hr]]
 @lru_cache(None)
 def mat(s):
  p=perm(s);return [coord(permute(v,p)) for v in cb]
 # Tables for low coefficients and their doubles for high coefficients.
 @lru_cache(None)
 def tables(s):
  m=mat(s);ts=[]
  for i in range(0,k,8):
   t=[Z]
   for v in m[i:i+8]:t += [plus(x,v) for x in t]
   ts.append(t)
  return ts
 def app(s,v):
  if v==Z or not s:return v
  x,y=v;r=Z
  for t in tables(s):
   r=plus(r,plus(t[x&255],twice(t[y&255])));x>>=8;y>>=8
   if not (x|y):break
  return r
 def local_four(labels):
  v=Z;x=0
  for s in reversed(labels):v=plus(v,permute(paths[s],perm(x)));x=smul(x,s)
  assert x==0;return coord(v)
 def global_four(p,h):
  a=b=0
  for i in range(15):
   j=i;ls=[]
   for _ in range(4):j,s=label(p,h,j);ls.append(s)
   assert j==i
   x,y=local_four(ls);a|=x<<(i*k);b|=y<<(i*k)
  return a,b
 # bad in W already killed, since W fixes all cosets. Outside W use reps over t=1.
 breps=[g for g in reps if g//n==1]
 print('global forbidden reps',len(breps),flush=True)
 gs=[(p,one) for p in sgens[:4]]+[(0,idx[(0,1,1,1)]),(0,idx[(0,1,1,2)])]
 reached={one};todo=deque([one])
 while todo:
  h=todo.popleft()
  for _,g in gs[-2:]:
   q=hmats[h][g]
   if q not in reached:reached.add(q);todo.append(q)
 assert len(reached)==60
 glabs=[[label(p,h,i) for i in range(15)] for p,h in gs]
 def gact(labs,v):
  x,y=v;a=b=0
  for j,s in labs:
   u,w=app(s,(x&mask,y&mask));a|=u<<(j*k);b|=w<<(j*k);x>>=k;y>>=k
  return a,b
 B=Z4Basis();todo=deque()
 for i in range(15):
  for x,y in evens:B.add((x<<(i*k),y<<(i*k)))
 def add(v):
  if B.add(v):todo.append(v)
 for b in breps:
  p=b%n;h=T[1];labs=[label(p,h,i) for i in range(15)]
  add(global_four(p,h))
  for i,(j,s) in enumerate(labs):
   if j<=i:continue
   jj,t=labs[j];assert jj==i
   m=mat(smul(t,s))
   for a in range(k):
    u,w=plus((1<<a,0),m[a]);v,z=app(s,(u,w));add((u<<(i*k)|v<<(j*k),w<<(i*k)|z<<(j*k)))
  print('global input',b,'ranks',B.ranks(),'seconds',perf_counter()-t0,flush=True)
 while todo:
  v=todo.popleft()
  for labs in glabs:add(gact(labs,v))
 print('global final ranks',B.ranks(),'Z4 factors',15*k-len(B.v),'Z2 factors',len(B.v)-len(B.u),'seconds',perf_counter()-t0,flush=True)
 survives=[g for g in good if B.reduce(global_four(g,one))!=Z]
 print('global good fourths',len(survives),'/',len(good),'seconds',perf_counter()-t0,flush=True)

if __name__=='__main__':local()
