#!/usr/bin/env python3
"""Direct verification of the mod-4 cyclic orbit certificate; no elimination."""
import json,sys
from collections import defaultdict
from itertools import product
from time import monotonic

def verify(filename):
 start=monotonic()
 def times(a,b):
  # polynomial product mod t^2+t+1
  c=(a if b&1 else 0)^((a<<1) if b&2 else 0)
  return c^7 if c&4 else c
 def det(h):a,b,c,d=h;return times(a,d)^times(b,c)
 H=[(1,0,0,1)]+[h for h in product(range(4),repeat=4) if det(h)==1 and h!=(1,0,0,1)]
 idx={h:i for i,h in enumerate(H)};assert len(H)==60
 def mm(h,j):return tuple(times(h[2*i],j[k])^times(h[2*i+1],j[k+2]) for i in range(2) for k in range(2))
 mt=[[idx[mm(h,j)] for j in H] for h in H]
 def apply(h,w):
  a,b,c,d=h;out=0
  for shift in (0,4):
   u,v=(w>>shift)&3,(w>>(shift+2))&3
   out|=(times(a,u)^times(b,v))<<shift
   out|=(times(c,u)^times(d,v))<<(shift+2)
  return out
 act=[[apply(h,w) for w in range(256)] for h in H]
 def mul(a,b):return ((a&255)^act[a>>8][b&255])|(mt[a>>8][b>>8]<<8)
 def good(q):return q<256 and times(q&3,(q>>6)&3)!=times((q>>2)&3,(q>>4)&3)
 n=15360;gens=[65,idx[(0,1,1,1)]<<8,idx[(0,1,1,2)]<<8];x,y,z=gens
 nxt=[[mul(a,g) for g in gens] for a in range(n)]
 p=[None]*n;seen={0};todo=[0]
 for a in todo:
  for i,b in enumerate(nxt[a]):
   if b not in seen:seen.add(b);p[b]=(a,i);todo.append(b)
 assert len(seen)==n
 def orbits(q,d):
  orbit=[-1]*n;members=[]
  for a in range(n):
   if orbit[a]>=0:continue
   group=[];b=a
   for _ in range(d):
    assert orbit[b]==-1;orbit[b]=len(members);group.append(b);b=mul(q,b)
   assert b==a;members.append(group)
  return orbit,members
 p5,m5=orbits(z,5);assert len(m5)==3072
 total=[0]*(3*len(m5));by=defaultdict(list)
 data=json.load(open(filename));assert isinstance(data,list)
 for order,q,u,i,c in data:
  assert order in (2,4) and 0<q<n and not good(q) and c in (1,2,3)
  qq=mul(q,q);assert (qq==0 if order==2 else qq!=0 and mul(qq,qq)==0)
  if u==-1:
   assert order==2 and i==-1
   word=[];a=q
   while a:a,j=p[a];word.append(j)
   a=0
   for j in word[::-1]*2:
    total[3*p5[a]+j]=(total[3*p5[a]+j]+2*c)%4;a=nxt[a][j]
   assert a==0
  else:
   assert u>=0 and i in (0,1,2);by[order,q].append((u,i,c))
 for (order,q),terms in by.items():
  orb,mem=orbits(q,order);nn=len(mem);nnxt=[[orb[b] for b in nxt[g[0]]] for g in mem]
  par=[None]*nn;seen={0};todo=[0]
  for a in todo:
   for j,b in enumerate(nnxt[a]):
    if b not in seen:seen.add(b);par[b]=(a,j);todo.append(b)
  assert len(seen)==nn
  coeff=[0]*(3*nn)
  for u,i,c in terms:
   assert u<nn;v=nnxt[u][i]
   coeff[3*u+i]+=c
   while u:
    u,j=par[u];coeff[3*u+j]+=c
   while v:
    v,j=par[v];coeff[3*v+j]-=c
  balance=[0]*nn
  for e,c in enumerate(coeff):
   c%=4
   if not c:continue
   u,j=divmod(e,3);v=nnxt[u][j];balance[u]-=c;balance[v]+=c
   for a in mem[u]:
    k=3*p5[a]+j;total[k]=(total[k]+c*(4//order))%4
  assert all(v%4==0 for v in balance)
 target=[0]*len(total);a=0
 for _ in range(4):target[3*p5[a]]=(target[3*p5[a]]+1)%4;a=nxt[a][0]
 assert a==0 and any(target)
 assert total==target, 'certificate does not equal the fourth-power chain'
 print('PASS direct certificate:',len(data),'terms;',len(by),'orbit graphs;',len(total),'edge coordinates; seconds',round(monotonic()-start,3))
if __name__=='__main__':verify(sys.argv[1])
