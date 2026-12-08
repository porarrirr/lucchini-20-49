from itertools import product

def mul(a,b):
 z=0
 while b:
  if b&1:z^=a
  b>>=1;a<<=1
  if a&4:a^=7
 return z

def act(h,w):
 a,b,c,d=h;x,y,z,t=[(w>>(2*i))&3 for i in range(4)]
 return (mul(a,x)^mul(b,y))|((mul(c,x)^mul(d,y))<<2)|((mul(a,z)^mul(b,t))<<4)|((mul(c,z)^mul(d,t))<<6)
s=[act((1,1,0,1),w) for w in range(256)];t=[act((0,2,3,1),w) for w in range(256)]
def dot(m,w):return (m&w).bit_count()%2
def perm(m,base):return [base[p&255]|((p>>8^dot(m,p&255))<<8) for p in range(512)]
def permute(a,p):
 z=0
 while a:
  q=a&-a;a^=q;z^=1<<p[q.bit_length()-1]
 return z

def insert(B,a):
 while a:
  i=a.bit_length()-1
  if i in B:a^=B[i]
  else:B[i]=a;return True
 return False

def member(B,a):
 while a:
  i=a.bit_length()-1
  if i not in B:return False
  a^=B[i]
 return True

def local(eps):
 sp=perm(0,s); B={}; count=0
 for p in range(512):
  b2=p^sp[p]^(eps<<8)
  if not b2:continue
  for x in range(512):
   x2=x^b2
   if x>x2:continue
   bx=p^sp[x];bx3=p^sp[x2]
   insert(B,(1<<x)^(1<<x2)^(1<<(512+bx))^(1<<(512+bx3)));count+=1
 print('local',eps,count,len(B),flush=True)
 return [v for i,v in B.items() if i<512]

def run():
 masks=[m for m in range(256) if all(dot(m,s[w])==dot(m,w) for w in range(256))]
 assert len(masks)==16
 for eps in (0,1):
  rows=local(eps)
  for m in masks:
   sp=perm(m,s);tp=perm(0,t)
   assert all(sp[sp[p]]==p and tp[tp[tp[p]]]==p for p in range(512))
   st=[sp[tp[p]] for p in range(512)]
   assert all(st[st[st[st[st[p]]]]]==p for p in range(512))
   lam=next(l for l in range(256) if all(dot(l,s[w]^w)==dot(m,w) for w in range(256)))
   shear=perm(lam,list(range(256)))
   B={};q=[]
   for r in rows:
    r=permute(r,shear)
    if insert(B,r):q.append(r)
   for r in q:
    for pp in (sp,tp):
     z=permute(r,pp)
     if insert(B,z):q.append(z)
   print(eps,m,lam,len(B),member(B,1^(1<<256)),flush=True)
if __name__=='__main__':run()
