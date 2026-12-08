from itertools import product
from time import monotonic
import sys

def fm(a,b):
 r=0
 while b:
  if b&1:r^=a
  b>>=1;a<<=1
  if a&4:a^=7
 return r
M=[[fm(a,b) for b in range(4)] for a in range(4)]
def mm(a,b):return tuple(M[a[2*i]][b[j]]^M[a[2*i+1]][b[j+2]] for i in range(2) for j in range(2))
def det(a):return M[a[0]][a[3]]^M[a[1]][a[2]]
I=(1,0,0,1);vs=list(product(range(4),repeat=4));wi={v:i for i,v in enumerate(vs)};hs=[I]+[v for v in vs if det(v)==1 and v!=I];hi={h:i for i,h in enumerate(hs)};ha=[[hi[mm(h,k)] for k in hs] for h in hs];act=[[wi[mm(h,w)] for w in vs] for h in hs]
def mul(a,b):
 h,w=divmod(a,256);k,v=divmod(b,256);return 256*ha[h][k]+(w^act[h][v])
x=wi[I];mode=sys.argv[1];gens=[x,256*hi[(0,1,1,1)],256*hi[(0,1,1,2)]] if mode=='global' else [x,wi[(0,0,1,0)],wi[(0,0,2,0)],wi[(0,0,0,1)],wi[(0,0,0,2)],256*hi[(1,1,0,1)],256*hi[(1,2,0,1)]]
d=len(gens);els=[0];ids={0:0};tree=set();right=[]
for a in els:
 row=[]
 for i,g in enumerate(gens):
  b=mul(a,g)
  if b not in ids:ids[b]=len(els);els.append(b);tree.add((len(right),i))
  row.append(ids[b])
 right.append(row)
n=len(els);assert n==(15360 if mode=='global' else 1024),n
edges=[];m=0
for j in range(n):
 row=[]
 for i in range(d):
  if (j,i) in tree:row.append(0)
  else:row.append(1<<m);m+=1
 edges.append(row)
print(mode,n,m,flush=True)
def add(u,v):
 a,b=u;c,e=v;return a^c,b^e^(a&c)
def neg(u):a,b=u;return a,b^a
odd={};binary={};start=monotonic()
def red2(v):
 while v:
  k=v.bit_length()-1;r=binary.get(k)
  if r is None:break
  v^=r
 return v
def push2(v):
 v=red2(v)
 if v:binary[v.bit_length()-1]=v
def push(a,b):
 while a:
  j=a.bit_length()-1;r=odd.get(j)
  if r is None:
   if (b>>j)&1:b^=a
   odd[j]=(a,b);push2(a);return
  c,e=r
  if not ((b>>j)&1):e^=c
  b^=e^(a&c);a^=c
 if b:push2(b)
if mode=='global':
 for i,k in [(1,3),(2,5)]:
  seen=set()
  for j in range(n):
   if j in seen:continue
   u=j;v=0
   for _ in range(k):seen.add(u);v^=edges[u][i];u=right[u][i]
   assert u==j;push(v,0)
target=edges[0][0]^edges[right[0][0]][0];assert target
def good(a):return a<256 and det(vs[a])!=0
bad2=[a for a in els if a and mul(a,a)==0 and not good(a)];bad4=[a for a in els if (b:=mul(a,a)) and mul(b,b)==0 and a<mul(b,a)]
def orbit_rows(q,k):
 orb=[-1]*n;members=[]
 for j,a in enumerate(els):
  if orb[j]>=0:continue
  ix=len(members);o=[];b=a
  for _ in range(k):
   u=ids[b];assert orb[u]<0;orb[u]=ix;o.append(u);b=mul(q,b)
  assert b==a;members.append(o)
 N=len(members);paths=[None]*N;paths[orb[0]]=(0,0);todo=[orb[0]]
 for u in todo:
  p=paths[u];o=members[u]
  for i in range(d):
   v=orb[right[o[0]][i]];mask=0
   for j in o:mask^=edges[j][i]
   e=(mask,0)
   if paths[v] is None:paths[v]=add(p,e);todo.append(v)
   else:
    a,b=add(add(p,e),neg(paths[v]))
    if k==4:push(a,b)
    else:push2(a)
 assert len(todo)==N
print('bad',len(bad2),len(bad4),'initial ranks',len(odd),len(binary),flush=True)
# Only need bad involutions generating Q: norm closure plus constants for all
# other involutions could matter, so do not claim nonmembership on subset.
for k,qs in [(2,bad2),(4,bad4)]:
 for it,q in enumerate(qs):
  orbit_rows(q,k)
  if not red2(target):
   print('KILLED',k,it+1,q,len(odd),len(binary),monotonic()-start,flush=True);sys.exit(0)
  if it<5 or (it+1)%10==0:print('progress',k,it+1,q,len(odd),len(binary),round(monotonic()-start,2),flush=True)
print('SURVIVES',len(odd),len(binary),hex(red2(target)),monotonic()-start,flush=True)
