#!/usr/bin/env python3
"""Spanning local Z/4 character family on global Cayley graph."""
import sys
import crown_global_binary as B
L=[];P=[]
for line in open(sys.argv[2]):
 if line.startswith('LIFT '):L.append([tuple(map(int,x.split(':'))) for x in line.split()[2:]])
 if line.startswith('PURE '):P.append([int(x) for x in line.split()[2:]])
assert len(L)==7 and len(P)==431
N=1024;d0=7;n=B.n;d=B.d;m=len(B.non)
lo=[0]*(N*d0);hi=[0]*(N*d0);pu=[0]*(N*d0)
for i,es in enumerate(L):
 for e,v in es:
  if v&1:lo[e]|=1<<i
  if v&2:hi[e]|=1<<i
for i,es in enumerate(P):
 for e in es:pu[e]|=1<<i
nb={}
def push(b,x):
 while x:
  j=x.bit_length()-1
  if j in b:x^=b[j]
  else:b[j]=x;return
for a in range(1,N):
 a2=B.lm(a,a)
 if not a2:continue
 a3=B.lm(a2,a)
 if a>a3:continue
 seen=set()
 for x in range(N):
  if x in seen:continue
  ys=[x,B.lm(a,x),B.lm(a2,x),B.lm(a3,x)];seen.update(ys)
  push(nb,sum(1<<y for y in ys))
def nullbasis(b,k):
 out=[]
 for f in range(k):
  if f in b:continue
  x=1<<f
  for j in sorted(b):
   if (b[j]&x).bit_count()&1:x^=1<<j
  out.append(x)
 return out
extra=nullbasis(nb,N);assert len(extra)==74
ex=[0]*N
for i,v in enumerate(extra):
 while v:
  z=v&-v;ex[z.bit_length()-1]|=1<<i;v^=z
pcount=len(P)+len(extra)*len(B.words)
def add(a,b,c,e):return a^c,b^e^(a&c)
VL=[];VH=[];VP=[]
for j,word in enumerate(B.words):
 al=[];ah=[];ap=[]
 for t in range(N):
  a=t;l=1<<(len(L)+j);h=0;p=ex[t]<<(len(P)+len(extra)*j)
  for k in word:
   e=a*d0+k;l,h=add(l,h,lo[e],hi[e]);p^=pu[e];a=B.lm(a,B.lg[k])
  al.append(l);ah.append(h);ap.append(p)
 VL.append(al);VH.append(ah);VP.append(ap)
cl=[0]*(n*d);ch=[0]*(n*d);cp=[0]*(n*d)
for x in range(n):
 for j in range(d):
  k=B.sch.get((B.cos[x],j))
  if k is not None:
   t=B.tc[x];e=x*d+j;cl[e]=VL[k][t];ch[e]=VH[k][t];cp[e]=VP[k][t]
def normal4(l,h):
 pl=[0]*n;ph=[0]*n
 for y in B.queue[1:]:
  x,j=B.par[y];e=x*d+j;pl[y],ph[y]=add(pl[x],ph[x],l[e],h[e])
 a=[];b=[]
 for e in B.non:
  x,j=divmod(e,d);y=B.R[x][j]
  u,v=add(l[e],h[e],pl[x],ph[x]);u,v=add(u,v,pl[y],ph[y]^pl[y]);a.append(u);b.append(v)
 return a,b
A,Ah=normal4(cl,ch);assert A==B.C
Ap=B.normal(cp)
low0=nullbasis(B.constraints,len(B.L)+len(B.words));low=[];bl={}
for c in low0:
 x=sum(((a&c).bit_count()&1)<<j for j,a in enumerate(A))
 while x:
  j=x.bit_length()-1
  if j in bl:x^=bl[j]
  else:bl[j]=x;low.append(c);break
l=len(low);assert l==9
def val(lo,hi,c):return ((lo&c).bit_count()+2*(hi&c).bit_count())&3
target_lo=cl[2]^cl[B.w*d+2]
print('local pure generators',pcount,'low directions',l,flush=True)
