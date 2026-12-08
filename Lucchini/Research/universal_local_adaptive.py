"""Exact universal local relation cover; adaptive quotient elimination."""
import pickle
from collections import deque
from time import monotonic
import numpy as np
T=1024;tab=np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],dtype=np.uint16)
a=np.arange(T,dtype=np.uint16);x=a[:,None];y=a[None,:];right=(x^y)^tab[x>>8,(y>>2)&3]^(tab[x>>8,(y>>6)&3]<<4)
gens=[4,8,64,128,256,512,65];d=len(gens);adj=right[:,gens]
seen={0};todo=deque([0]);tree=[];ts=set()
while todo:
 x=todo.popleft()
 for i,y in enumerate(adj[x]):
  y=int(y)
  if y not in seen:seen.add(y);todo.append(y);tree.append((x,i,y));ts.add((x,i))
assert len(seen)==T
edge=[[-1]*d for _ in range(T)];edges=[]
for x in range(T):
 for i,y in enumerate(adj[x]):
  if (x,i) not in ts:edge[x][i]=len(edges);edges.append((x,i,int(y)))
m=len(edges)
def add(u,v):
 a,b=u;c,e=v;return a^c,b^e^(a&c)
def neg(u):return u[0],u[1]^u[0]
def bitindices(a):
 while a:
  z=a&-a;yield z.bit_length()-1;a^=z
class Mod4:
 def __init__(self,odd=None,binary=None):self.odd={} if odd is None else odd;self.binary={} if binary is None else binary
 def binpush(self,v):
  while v:
   j=v.bit_length()-1
   if j not in self.binary:self.binary[j]=v;return True
   v^=self.binary[j]
  return False
 def push(self,a,b):
  while a:
   j=a.bit_length()-1
   if j not in self.odd:
    if (b>>j)&1:b^=a
    self.odd[j]=(a,b);self.binpush(a);return True
   c,e=self.odd[j]
   if not ((b>>j)&1):e^=c
   b^=e^(a&c);a^=c
  return self.binpush(b)
 def projection(self,m):
  freeB=[j for j in range(m) if j not in self.binary];freeO=[j for j in range(m) if j not in self.odd and j in self.binary]
  assert set(freeB).isdisjoint(self.odd)
  fB={j:i for i,j in enumerate(freeB)};fO={j:i+len(freeB) for i,j in enumerate(freeO)}
  chars=[]
  for j in freeB:
   u=1<<j
   for k,row in sorted(self.binary.items()):
    if (row&u).bit_count()&1:u^=1<<k
   chars.append(u)
  def twoproj(v):return sum(((v&u).bit_count()&1)<<i for i,u in enumerate(chars))
  P=[];reps=[]
  for j in range(m):
   if j in fB:P.append((1<<fB[j],0))
   elif j in fO:P.append((twoproj(1<<j),1<<fO[j]))
   else:
    a,b=self.odd[j];assert not (b>>j&1)
    v=(0,twoproj(b))
    for k in bitindices(a^(1<<j)):
     assert k<j;v=add(v,P[k])
    P.append(neg(v))
  for j in freeB:reps.append((1<<j,0))
  for j in freeO:
   s=sum(1<<freeB[i] for i in bitindices(twoproj(1<<j)))
   reps.append(((1<<j)|s,s))
  def project(a,b):
   v=(0,twoproj(b))
   for j in bitindices(a):v=add(v,P[j])
   return v
  assert all(project(a,b)==(0,0) for a,b in self.odd.values())
  assert all(twoproj(b)==0 for b in self.binary.values())
  assert all(project(*r)==((1<<i,0) if i<len(freeB) else (0,1<<i)) for i,r in enumerate(reps))
  return P,reps,len(freeB),len(freeO)
def good(x):
 if x>>8:return False
 a,b,c,d=[(x>>(2*i))&3 for i in range(4)]
 return tab[a,d]!=tab[b,c]

def complete(path='local_exact_adaptive.pkl'):
 start=monotonic();D=Mod4();P=[(1<<j,0) for j in range(m)];C=Mod4();groups={}
 for a in range(1,T):
  if good(a):continue
  sq=int(right[a,a]);cyc=tuple(sorted({0,a,sq,int(right[sq,a])}));groups[cyc]=len(cyc)
 count=0;new=0
 for i_group,(cyc,k) in enumerate(sorted(groups.items(),key=lambda a:-a[1]),1):
  orb=[-1]*T;members=[]
  for g in range(T):
   if orb[g]>=0:continue
   s=[int(right[a,g]) for a in cyc];idx=len(members);members.append(s)
   for b in s:orb[b]=idx
  r=len(members);paths=[None]*r;orig=[None]*r;paths[0]=orig[0]=(0,0);todo=deque([0])
  while todo:
   u=todo.popleft();rep=members[u][0]
   for i,b in enumerate(adj[rep]):
    v=orb[b];e=0;z=(0,0)
    for g in members[u]:
     j=edge[g][i]
     if j>=0:e|=1<<j;z=add(z,P[j])
    p=add(paths[u],z);o=add(orig[u],(e,0))
    if paths[v] is None:paths[v]=p;orig[v]=o;todo.append(v);continue
    a,b=add(p,neg(paths[v]));x,y=add(o,neg(orig[v]));count+=1
    if k==2:a,b=0,a;x,y=0,x
    if C.push(a,b):
     assert D.push(x,y);new+=1
  if i_group in (5,15,30,60,120,240,360,483):
   P,reps,c4,c2=D.projection(m);C=Mod4()
   print('checkpoint',i_group,'rows',count,'C4',c4,'C2',c2,'seconds',monotonic()-start,flush=True)
 print('complete',count,'new',new,'rank odd',len(D.odd),'rank binary',len(D.binary),'seconds',monotonic()-start,flush=True)
 assert P[edge[65][-1]][0]
 pickle.dump((P,reps,c4,c2),open(path,'wb'))
if __name__=='__main__':
 import sys
 complete(sys.argv[1] if len(sys.argv)>1 else 'local_exact_adaptive.pkl')
