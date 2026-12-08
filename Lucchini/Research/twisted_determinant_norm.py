# Adapted from PR #79, central_norm_z4_certificate.py; local h^2 central twist.
#!/usr/bin/env python3
from itertools import product
from time import monotonic
import argparse

def add(u,v):
 a,b=u;c,d=v;return a^c,b^d^(a&c)
def neg(u):a,b=u;return a,b^a
def twice(u):return 0,u[0]
class Basis:
 def __init__(self):self.b={}
 def insert(self,u):
  a,b=u;changed=False
  while a or b:
   j=(a|b).bit_length()-1;bit=1<<j
   v=self.b.get(j)
   if v is None:
    if a&bit:
     self.b[j]=(a,b^a if b&bit else b)
     return True
    self.b[j]=(a,b);changed=True;a,b=0,a;continue
   c,d=v
   if c&bit:
    if a&bit:
     if not b&bit:d^=c
    else:c,d=0,c
    a,b=a^c,b^d^(a&c)
   elif not a&bit:a,b=a^c,b^d^(a&c)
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
    a,b=a^c,b^d^(a&c)
   elif not a&bit:a,b=a^c,b^d^(a&c)
   else:return a,b
  return 0,0

class Tracked:
 def __init__(self):self.b={}
 def insert(self,u,p):
  while u!=(0,0):
   a,b=u;j=(a|b).bit_length()-1;bit=1<<j;v=self.b.get(j)
   if v is None:
    if a&bit:
     if b&bit:u,p=neg(u),neg(p)
     self.b[j]=(u,p);return
    self.b[j]=(u,p);u,p=twice(u),twice(p);continue
   r,t=v;c,d=r
   if c&bit:
    if a&bit:
     if not b&bit:r,t=neg(r),neg(t)
    else:r,t=twice(r),twice(t)
    u,p=add(u,r),add(p,t)
   elif not a&bit:u,p=add(u,r),add(p,t)
   else:
    if b&bit:u,p=neg(u),neg(p)
    self.b[j]=(u,p);u,p=add(r,twice(u)),add(t,twice(p))
 def representation(self,u):
  p=(0,0)
  while u!=(0,0):
   a,b=u;j=(a|b).bit_length()-1;bit=1<<j;r,t=self.b[j];c,d=r
   if c&bit:
    if a&bit:
     if not b&bit:r,t=neg(r),neg(t)
    else:r,t=twice(r),twice(t)
   else:assert not a&bit
   u,p=add(u,r),add(p,t)
  return neg(p)

def support(v):
 while v:
  b=v&-v;yield b.bit_length()-1;v^=b

def terms(p):
 a,b=p
 for i in support(a|b):yield i,((a>>i)&1)+2*((b>>i)&1)

def run(center_bits, twist):
 start=monotonic()
 def fm(a,b):
  c=(a if b&1 else 0)^((a<<1) if b&2 else 0)
  return c^7 if c&4 else c
 def det(u,v):return fm(u&3,v>>2)^fm(u>>2,v&3)
 def f(a):return a^fm(a,a) if center_bits==1 else a
 p=256<<center_bits;H=[h for h in product(range(4),repeat=4) if fm(h[0],h[3])^fm(h[1],h[2])==1]
 def act(h,w):
  a,b,c,d=h;r=w&~255
  for j in (0,4):
   u,v=(w>>j)&3,(w>>(j+2))&3
   r|=(fm(a,u)^fm(b,v))<<j;r|=(fm(c,u)^fm(d,v))<<(j+2)
  return r
 h=(1,1,0,1);ha=[act(h,w) for w in range(p)]
 def mul(g,k):
  a,b=g&(p-1),k&(p-1);hbit=g//p;j=k//p
  v=ha[b] if hbit else b;w=a&255
  return (w^(v&255))|(((a>>8)^(v>>8)^f(det(w&15,(v>>4)&15))^(twist if hbit and j else 0))<<8)|((hbit^j)*p)
 B=Basis();num=0;src=[]
 for b in range(p,2*p):
  bb=mul(b,b)
  if not bb or b>mul(bb,b):continue
  for x in range(p):
   z=mul(bb,x)
   if x<z:
    r=((1<<x)^(1<<mul(b,x))^(1<<z)^(1<<mul(b,z)),0)
    if B.insert(r):src.append((b,x,r))
  num+=1
  if num%60==0:print('local',center_bits,num,'pivots',len(B.b),'unit',sum(bool(a>>j&1) for j,(a,b) in B.b.items()),'seconds',round(monotonic()-start,2),flush=True)
 T=Tracked()
 for i,(b,x,r) in enumerate(src):T.insert(r,(1<<i,0))
 assert {j:r for j,(r,pr) in T.b.items()}==B.b
 L=[(r,pr) for j,(r,pr) in T.b.items() if j<p];C=Basis();U=Tracked();src2=[]
 # Direct scalar replay of each local certificate, with all outside-P
 # coordinates checked. This permits transport by arbitrary lifts of H.
 local=[]
 for r,pr in L:
  a=[0]*(2*p)
  for i,k in terms(pr):
   b,x,_=src[i];cur=x;orbit=set()
   for _ in range(4):
    orbit.add(cur);a[cur]=(a[cur]+k)%4;cur=mul(b,cur)
   assert b>=p and cur==x and len(orbit)==4
  expected=[0]*(2*p)
  for i,k in terms(r):expected[i]=k
  assert a==expected and not any(a[p:])
  local.append(a[:p])
 def trans(v,h):
  r=0
  while v:
   bit=v&-v;j=bit.bit_length()-1;v^=bit;r^=1<<act(h,j)
  return r
 targets=[(1^(1<<(256*c)),1<<(256*c)) for c in range(1,1<<center_bits)]
 for h in H:
  for i,((a,b),pr) in enumerate(L):
   r=(trans(a,h),trans(b,h))
   if C.insert(r):
    U.insert(r,(1<<len(src2),0));src2.append((h,i))
  if all(C.reduce(t)==(0,0) for t in targets):break
 print('FINAL',center_bits,'local pivots',len(B.b),'local intersection',len(L),'global intersection pivots',len(C.b),'unit',sum(bool(a>>j&1) for j,(a,b) in C.b.items()),'targets survive',[C.reduce(t)!=(0,0) for t in targets],'seconds',round(monotonic()-start,2),flush=True)
 assert {j:r for j,(r,pr) in U.b.items()}==C.b
 assert all(C.reduce(t)==(0,0) for t in targets)
 for c,target in enumerate(targets,1):
  a=[0]*p;count=0
  for i,k in terms(U.representation(target)):
   h,j=src2[i];count+=1
   for v,val in enumerate(local[j]):
    if val:
     z=act(h,v);a[z]=(a[z]+k*val)%4
  assert all(v==(1 if i==0 else 3 if i==256*c else 0) for i,v in enumerate(a))
  print('PASS direct two-level Z4 norm replay',center_bits,twist,c,'terms',count,flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--center',type=int,default=1);p.add_argument('--twist',type=int,default=1);a=p.parse_args()
 assert a.center in (1,2) and 0<=a.twist<(1<<a.center)
 run(a.center,a.twist)
