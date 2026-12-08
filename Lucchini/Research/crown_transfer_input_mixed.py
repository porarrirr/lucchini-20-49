from collections import deque
import sys,time
mode=sys.argv[1] if len(sys.argv)>1 else 'sylow'
def fm(a,b):
 r=0
 while b:
  if b&1:r^=a
  b>>=1;a<<=1
  if a&4:a^=7
 return r
F=[[fm(a,b) for b in range(4)] for a in range(4)]
def mat(a,b):
 return sum((F[(a>>(4*i))&3][(b>>(2*j))&3]^F[(a>>(4*i+2))&3][(b>>(4+2*j))&3])<<(4*i+2*j) for i in range(2) for j in range(2))
def act(h,v):
 return (F[h&3][v&3]^F[(h>>2)&3][v>>2])|((F[(h>>4)&3][v&3]^F[h>>6][v>>2])<<2)
I=65
def u(h):return I|(h<<2)
H=[I]+([h for h in range(256) if h!=I and F[h&3][h>>6]^F[(h>>2)&3][(h>>4)&3]==1] if mode=='global' else [u(h) for h in range(1,4)])
hi={h:i for i,h in enumerate(H)}; ht=[[hi[mat(h,k)]<<8 for k in H] for h in H];at=[[act(h,v&15)|(act(h,v>>4)<<4) for v in range(256)] for h in H]
def mul(a,b):return ht[a>>8][b>>8]|((a&255)^at[a>>8][b&255])
z=65
if mode=='global':
 for h in H[1:]:
  if mat(mat(h,h),h)!=I:continue
  s={I};qu=[I]
  for x in qu:
   for g in (u(1),h):
    y=mat(x,g)
    if y not in s:s.add(y);qu.append(y)
  if len(s)==60:break
 else:raise AssertionError('generators')
 gens=[hi[u(1)]<<8,hi[h]<<8,z]
else:gens=[4,8,64,128,256,512,z]
n=len(H)*256;d=len(gens);nxt=[[mul(a,g) for g in gens] for a in range(n)]
par=[-1]*n;pe=[-1]*n;par[0]=0;seq=[0]
for a in seq:
 for j,b in enumerate(nxt[a]):
  if par[b]<0:par[b]=a;pe[b]=j;seq.append(b)
assert len(seq)==n
m=0;idx=[]
for a in range(n):
 row=[]
 for j,b in enumerate(nxt[a]):
  if b and par[b]==a and pe[b]==j:row.append(0)
  else:row.append(1<<m);m+=1
 idx.append(row)
assert m==1+n*(d-1)
target=idx[z][-1];assert target and not idx[0][-1]
odd={};even={}
def reduce2(x):
 while x:
  b=x&-x
  if b not in even:return x
  x^=even[b]
 return 0
def add2(x):
 x=reduce2(x)
 if x:even[x&-x]=x

def add4(a,b,c,e):return a^c,b^e^(a&c)
def push(a,b):
 while a:
  p=a&-a
  if p not in odd:
   if b&p:b^=a
   odd[p]=(a,b);add2(a);return
  c,e=odd[p]
  if not b&p:e^=c
  a,b=add4(a,b,c,e)
 add2(b)
def good(a):return not a>>8 and F[a&3][(a>>6)&3]!=F[(a>>2)&3][(a>>4)&3]
bad2=[];bad4=[]
for a in range(1,n):
 if good(a):continue
 a2=mul(a,a)
 if a2==0:bad2.append(a)
 elif mul(a2,a2)==0 and a<mul(a,a2):bad4.append(a)
print(n,d,m,target.bit_length()-1,len(bad2)+len(bad4))
for row in nxt:print(*row)
for row in idx:print(*(x.bit_length()-1 for x in row))
import random
random.Random(42).shuffle(bad4)
for o,arr in [(4,bad4),(2,bad2)]:
 for a in arr:
  print(a,o);print(*(mul(a,v) for v in range(n)))
