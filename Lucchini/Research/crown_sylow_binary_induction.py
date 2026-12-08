from collections import deque
from time import perf_counter
import sys

def mul(a,b):
 r=0
 while b:
  if b&1:r^=a
  b>>=1;a<<=1
  if a&4:a^=7
 return r
def det(u,v):return mul(u&3,v>>2)^mul(u>>2,v&3)
def tr(x):return x^mul(x,x)
def bits(x):
 while x:
  b=x&-x; yield b.bit_length()-1;x^=b
class Basis:
 def __init__(self):self.b={}
 def reduce(self,v):
  while v:
   p=v.bit_length()-1
   if p not in self.b:return v
   v^=self.b[p]
  return 0
 def add(self,v):
  v=self.reduce(v)
  if v:self.b[v.bit_length()-1]=v;return True
  return False

def check(center_bits):
 start=perf_counter();n=256<<center_bits;N=4*n;cproj=tr if center_bits==1 else lambda z:z
 def pmul(x,y):return x^y^(cproj(det(x&15,y>>4&15))<<8)
 def act(u,t):return ((u&3)^mul(t,u>>2))| (u&12)
 def alpha(x,t):return act(x&15,t)|(act(x>>4&15,t)<<4)|(x&~255)
 def gmul(x,y):return pmul(x&(n-1),alpha(y&(n-1),x//n))|((x^y)&~(n-1))
 gens=[4,8,64,128,n,2*n];d=len(gens)
 nxt=[[gmul(x,g) for g in gens] for x in range(N)]
 words=[None]*N; words[0]=(); paths=[0]*N;todo=deque([0])
 while todo:
  x=todo.popleft()
  for j,y in enumerate(nxt[x]):
   if words[y] is None:words[y]=words[x]+(j,);paths[y]=paths[x]^(1<<(d*x+j));todo.append(y)
 assert all(w is not None for w in words)
 bad=[g for g in range(n,N) if gmul(g,g)!=0];good=[g for g in range(n) if pmul(g,g)!=0]
 def loop(g,x):
  v=0;a=x
  for j in words[g]*4:v^=1<<(d*x+j);x=nxt[x][j]
  assert x==a
  return v
 perms=[[d*gmul(g,x)+j for x in range(N) for j in range(d)] for g in gens]
 B=Basis();todo=deque()
 def add(v):
  if B.add(v):todo.append(v)
 for g in bad:add(loop(g,0))
 print('initial rank',len(B.b),flush=True)
 while todo:
  v=todo.popleft();I=list(bits(v))
  for perm in perms:
   w=0
   for i in I:w^=1<<perm[i]
   add(w)
 print('loop rank',len(B.b),'dim',1+(d-1)*N-len(B.b),'time',perf_counter()-start,flush=True)
 survivors=[g for g in good if B.reduce(loop(g,0))]
 print('good survivors before norms',len(survivors),'/',len(good),flush=True)
 if not survivors:return
 # project fundamental cycles into quotient, as in PR17
 def full(v):
  r=0
  while v:
   i=v.bit_length()-1
   if i in B.b:v^=B.b[i]
   else:r^=1<<i;v^=1<<i
  return r
 C=Basis()
 for x in range(N):
  for j,y in enumerate(nxt[x]):C.add(full(paths[x]^paths[y]^(1<<(d*x+j))))
 cb=list(C.b.values());idx={v.bit_length()-1:i for i,v in enumerate(cb)};k=len(cb)
 assert k+len(B.b)==1+(d-1)*N
 from functools import lru_cache
 @lru_cache(None)
 def unit(i):return full(1<<i)
 def project(v):
  r=0
  for i in bits(v):r^=unit(i)
  return r
 def coord(v):
  v=project(v);r=0
  while v:
   i=v.bit_length()-1;j=idx[i];r^=1<<j;v^=cb[j]
  return r
 def translate(v,perm):
  r=0
  for i in bits(v):r^=1<<perm[i]
  return r
 mats=[[coord(translate(v,p)) for v in cb] for p in perms]
 def lin(M,v):
  r=0
  for i in bits(v):r^=M[i]
  return r
 def action(g,v):
  for j in reversed(words[g]):v=lin(mats[j],v)
  return v
 left=set(bad);reps=[]
 while left:
  g=min(left);reps.append(g);left.remove(g);t=deque([g])
  while t:
   x=t.popleft()
   for z in gens:
    y=gmul(z,gmul(x,z))
    if y in left:left.remove(y);t.append(y)
 print('classes',len(reps),'dim',k,flush=True)
 D=Basis();todo=deque()
 def ins(v):
  if D.add(v):todo.append(v)
 for g in reps:
  powers=[g,gmul(g,g),gmul(g,gmul(g,g))]
  perms_g=[[d*gmul(z,x)+j for x in range(N) for j in range(d)] for z in powers]
  for v in cb:
   u=v
   for p in perms_g:u^=translate(v,p)
   ins(coord(u))
  print("norm progress",g,len(D.b),flush=True)
 while todo:
  v=todo.popleft()
  for M in mats:ins(lin(M,v))
 survivors=[g for g in good if D.reduce(coord(loop(g,0)))]
 print('norm rank',len(D.b),'remaining dim',k-len(D.b),'good survivors',len(survivors),'/',len(good),'time',perf_counter()-start,flush=True)
 # global induction
 if len(sys.argv)>2:
  keep=[i for i in range(k) if i not in D.b]
  def quotient(v):
   v=coord(v);r=0
   while v:
    i=v.bit_length()-1
    if i in D.b:v^=D.b[i]
    else:r^=1<<i;v^=1<<i
   return sum(((r>>i)&1)<<j for j,i in enumerate(keep))
  global_check(n,gmul,paths,[cb[i] for i in keep],quotient,translate,gens,lin,bad,good,reps,D)
def global_check(n,smul,paths,cb,coord,translate,sgens,lin,bad,good,reps,D):
 from itertools import product
 from functools import lru_cache
 from collections import deque
 start=perf_counter();k=len(cb);mask=(1<<k)-1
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
 def hp(h,p):return hv(h,p&15)|(hv(h,p>>4&15)<<4)|(p&~255)
 hact=[[hp(h,p) for p in range(n)] for h in range(60)]
 def label(p,h,i):
  hr=hmats[h][rs[i]];j=lookup[hr];ri=inv[rs[j]]
  return j,hact[ri][p]+n*tidx[hmats[ri][hr]]
 @lru_cache(None)
 def perm(s):return [6*smul(s,x)+j for x in range(4*n) for j in range(6)]
 @lru_cache(None)
 def mat(s):
  if s==0:return [1<<i for i in range(k)]
  p=perm(s);return [coord(translate(v,p)) for v in cb]
 @lru_cache(None)
 def tables(s):
  m=mat(s);ts=[]
  for i in range(0,k,8):
   t=[0]
   for v in m[i:i+8]:t += [x^v for x in t]
   ts.append(t)
  return ts
 def app(s,v):
  if not v or not s:return v
  r=0
  for t in tables(s):
   r^=t[v&255];v>>=8
   if not v:break
  return r
 def local_four(labels):
  v=0;x=0
  for s in reversed(labels):
   v^=translate(paths[s],perm(x));x=smul(x,s)
  assert x==0
  return coord(v)
 def global_four(p,h):
  v=0
  for i in range(15):
   j=i;ls=[]
   for _ in range(4):j,s=label(p,h,j);ls.append(s)
   assert j==i
   v|=local_four(ls)<<(i*k)
  return v
 # Representatives for bad conjugacy classes in E: take local reps over fixed t=1.
 breps=[g for g in reps if g//n==1]
 print("global representatives",len(breps),flush=True)
 # P is generated by the four displayed vectors and their T-conjugates.
 gs=[(p,one) for p in sgens[:4]]+[(0,idx[(0,1,1,1)]),(0,idx[(0,1,1,2)])]
 # Verify these two H generators generate all 60 matrices.
 reached={one};todo=deque([one])
 while todo:
  h=todo.popleft()
  for _,g in gs[-2:]:
   q=hmats[h][g]
   if q not in reached:reached.add(q);todo.append(q)
 assert len(reached)==60
 glabs=[[label(p,h,i) for i in range(15)] for p,h in gs]
 def gact(labs,v):
  r=0
  for j,s in labs:
   if v&mask:r|=app(s,v&mask)<<(j*k)
   v>>=k
  return r
 B=Basis();todo=deque()
 def add(v):
  if B.add(v):todo.append(v)
 for b in breps:
  p=b%n;h=T[1];labs=[label(p,h,i) for i in range(15)]
  add(global_four(p,h))
  for i,(j,s) in enumerate(labs):
   if j==i:continue # local norm vanishes
   if i>j:continue # opposite-coordinate norms are translates by b
   jj,t=labs[j];assert jj==i
   m=mat(smul(t,s))
   for a in range(k):
    v=(1<<a)^m[a];add((v<<(i*k))|(app(s,v)<<(j*k)))
  print('global input',b,'rank',len(B.b),'seconds',perf_counter()-start,flush=True)
 print('global seed rank',len(B.b),flush=True)
 while todo:
  v=todo.popleft()
  for labs in glabs:add(gact(labs,v))
  if len(todo)%100==0:print('global closure',len(B.b),len(todo),'seconds',perf_counter()-start,flush=True)
 print('global final rank',len(B.b),'remaining',15*k-len(B.b),flush=True)
 survives=[g for g in good if B.reduce(global_four(g,one))]
 print('global good fourths',len(survives),'/',len(good),'seconds',perf_counter()-start,flush=True)
if __name__=='__main__':check(int(sys.argv[1]))
