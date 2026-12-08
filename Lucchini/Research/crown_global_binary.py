#!/usr/bin/env python3
"""Global mod-2 obstruction using the local T orbit-cycle dual basis."""
import itertools,sys
F=range(4)
def fm(a,b):
 r=0
 while b:
  if b&1:r^=a
  b>>=1;a<<=1
  if a&4:a^=7
 return r
def mm(a,b):
 x,y,z,w=a;u,v,s,t=b
 return (fm(x,u)^fm(y,s),fm(x,v)^fm(y,t),fm(z,u)^fm(w,s),fm(z,v)^fm(w,t))
I=(1,0,0,1)
H=[I]+[a for a in itertools.product(F,repeat=4) if a!=I and fm(a[0],a[3])^fm(a[1],a[2])==1]
assert len(H)==60
hi={h:i for i,h in enumerate(H)}
hmul=[[hi[mm(a,b)] for b in H] for a in H]
hinv=[r.index(0) for r in hmul]
def act(h,w):
 a,b,c,d=h
 def one(v):return (fm(a,v&3)^fm(b,v>>2))|((fm(c,v&3)^fm(d,v>>2))<<2)
 return one(w&15)|(one(w>>4)<<4)
action=[[act(h,w) for w in range(256)] for h in H]
def mul(x,y):
 a,b=x>>8,y>>8
 return ((hmul[a][b]<<8)^((x&255)^action[a][y&255]))
def inv(x):
 a=hinv[x>>8];return (a<<8)^action[a][x&255]
def local(x):return ((hi[(1,x>>8,0,1)])<<8)|(x&255)
T=[local(t) for t in range(1024)];ti={x:t for t,x in enumerate(T)}
def lm(x,y):return ti[mul(T[x],T[y])]
w=1|(1<<6)
lg=[]
for a in (1,2):lg += [a<<2,a<<6,a<<8]
lg+=[w]
assert len(lg)==7
G=[hi[(0,1,1,1)]<<8,hi[(0,1,1,2)]<<8,w]
n=15360;d=3
R=[[mul(x,g) for g in G] for x in range(n)]
L=[]
for line in open(sys.argv[1]):
 if line.startswith('DUAL '):L.append([int(x) for x in line.split()[2:]])
assert len(L)==7
lc=[0]*(1024*7)
for i,edges in enumerate(L):
 for e in edges:lc[e]^=1<<i
paths={0:()};queue=[0]
for x in queue:
 for i,g in enumerate(lg):
  y=lm(x,g)
  if y not in paths:paths[y]=paths[x]+(i,);queue.append(y)
assert len(queue)==1024
cos=[-1]*n;tc=[-1]*n;reps=[];tree=set()
def new(r):
 k=len(reps);reps.append(r)
 for t,x in enumerate(T):
  y=mul(x,r);assert cos[y]<0;cos[y]=k;tc[y]=t
new(0)
for i,r in enumerate(reps):
 for j in range(d):
  y=R[r][j]
  if cos[y]<0:tree.add((i,j));new(y)
assert len(reps)==15
sch={};words=[]
for i,r in enumerate(reps):
 for j in range(d):
  y=R[r][j];u=tc[y]
  if (i,j) in tree:assert u==0;continue
  sch[i,j]=len(words);words.append(paths[u])
assert len(words)==31
values=[]
for j,word in enumerate(words):
 vs=[]
 for t in range(1024):
  a=t;v=1<<(len(L)+j)
  for k in word:v^=lc[a*7+k];a=lm(a,lg[k])
  vs.append(v)
 values.append(vs)
co=[0]*(n*d)
for x in range(n):
 for j in range(d):
  k=sch.get((cos[x],j))
  if k is not None:co[x*d+j]=values[k][tc[x]]
par=[None]*n;par[0]=(0,0);queue=[0];tree_global=set()
for x in queue:
 for j,y in enumerate(R[x]):
  if par[y] is None:par[y]=(x,j);queue.append(y);tree_global.add(x*d+j)
assert len(queue)==n
non=[e for e in range(n*d) if e not in tree_global]
assert len(non)==30721
def normal(c):
 p=[0]*n
 for y in queue[1:]:
  x,j=par[y];p[y]=p[x]^c[x*d+j]
 return [c[e]^p[e//d]^p[R[e//d][e%d]] for e in non]
C=normal(co);k=len(L)+len(words)
def rank(rows):
 b={}
 for x in rows:
  while x:
   i=x.bit_length()-1
   if i in b:x^=b[i]
   else:b[i]=x;break
 return len(b)
print('local spanning cochains',k,'rank',rank(C),flush=True)
constraints={}
def push(x):
 while x:
  i=x.bit_length()-1
  if i in constraints:x^=constraints[i]
  else:constraints[i]=x;return
def contains(x):
 while x:
  i=x.bit_length()-1
  if i not in constraints:return False
  x^=constraints[i]
 return True
for idx,r in enumerate(reps):
 g=inv(r);trans=[0]*(n*d)
 for x in range(n):
  y=mul(g,x);trans[x*d:x*d+d]=co[y*d:y*d+d]
 D=normal(trans);basis={}
 for a,b in zip(C,D):
  while a:
   i=a.bit_length()-1
   if i in basis:a^=basis[i][0];b^=basis[i][1]
   else:basis[i]=(a,b);break
  if not a:push(b)
 target=co[2]^co[w*d+2]
 print('coset',idx,'constraints',len(constraints),'global dimension',rank(C)-len(constraints),'target killed',contains(target),flush=True)
 if contains(target):break
print('GLOBAL BINARY TARGET', 'KILLED' if contains(target) else 'SURVIVES',flush=True)
