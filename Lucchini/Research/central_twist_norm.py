import random, sys, time
from itertools import product
M=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
def dec(w):return tuple((w>>(2*i))&3 for i in range(4))
def enc(a,b,c,d):return a|(b<<2)|(c<<4)|(d<<6)
W=[dec(w) for w in range(256)]
H=[(a,b,c,d) for a,b,c,d in W if M[a][d]^M[b][c]==1]
def act(h,w):
 a,b,c,d=h;e,f,g,j=W[w]
 return enc(M[a][e]^M[b][g],M[a][f]^M[b][j],M[c][e]^M[d][g],M[c][f]^M[d][j])
def add(B,x):
 while x:
  p=x.bit_length()-1
  if p in B:x^=B[p]
  else:B[p]=x;return True
 return False
def reduce(B,x):
 while x:
  p=x.bit_length()-1
  if p not in B:return x
  x^=B[p]
 return 0
def span(xs):
 B={}
 for x in xs:add(B,x)
 return B
def bits(x):
 while x:
  l=x&-x;yield l.bit_length()-1;x^=l
def orth(B,n):
 # pivot at highest bit; solve ascending for pivot coordinates
 free=[i for i in range(n) if i not in B]
 out=[]
 # compute each coordinate as linear functional of free variables
 coord=[0]*n
 for j,i in enumerate(free):coord[i]=1<<j
 for i in sorted(B):
  v=0
  for j in bits(B[i]^(1<<i)):v^=coord[j]
  coord[i]=v
 for j in range(len(free)):
  out.append(sum(1<<i for i in range(n) if coord[i]>>j&1))
 assert all((x&v).bit_count()%2==0 for x in out for v in B.values())
 return out
def permute(x,perm):return sum(1<<perm[i] for i in bits(x))
def main(cdim):
 C=1<<cdim;P=256*C
 f=lambda x: (x>>1) if cdim==1 else x
 coc=[[f(M[a][j]^M[c][ff]) for ee,ff,gg,j in W] for a,b,c,d in W]
 mul=[[((p//C^q//C)*C)|((p%C)^(q%C)^coc[p//C][q//C]) for q in range(P)] for p in range(P)]
 h=(1,1,0,1); hp=[act(h,p//C)*C+p%C for p in range(P)]
 # All h^2 possibilities; local ideal in F2[P semidirect twisted C2].
 local=[]
 for twist in range(C):
  B={}; pairs=[]
  for p in range(P):
   s=mul[p][hp[p]]^twist
   if s==0:continue
   assert mul[s][s]==0
   # b^3 odd coordinate
   p3=mul[s][p]
   pairs.append((p,s,p3))
  rng=random.Random(2049+twist)
  # deterministic sampled valid norm rows; success is sufficient, no completeness assumed
  for _ in range(120000):
   p,s,p3=rng.choice(pairs); x=rng.randrange(P)
   row=(1<<x)^(1<<mul[s][x])^(1<<(P+mul[p][hp[x]]))^(1<<(P+mul[p3][hp[x]]))
   add(B,row)
  L={i:v for i,v in B.items() if i<P}
  print('twist',twist,'local',len(B),'P',len(L),flush=True)
  local.append(L)
 # common intersection of all local spaces and every central shear.
 dual=span(v for L in local for v in orth(L,P))
 shears=[[p^((p//C>>i&1)<<j) for p in range(P)] for i in range(8) for j in range(cdim)]
 queue=list(dual.values()); k=0
 while k<len(queue):
  x=queue[k];k+=1
  for p in shears:
   y=permute(x,p)
   if add(dual,y):queue.append(y)
 common=orth(dual,P)
 print('common',len(common),flush=True)
 # generate global H conjugate span; shears preserve common and commute with H up to a shear
 G=span(common); queue=list(G.values());k=0
 perms=[[act(h,p//C)*C+p%C for p in range(P)] for h in [(1,1,0,1),(0,1,1,0),(1,2,0,1)]]
 while k<len(queue):
  x=queue[k];k+=1
  for p in perms:
   y=permute(x,p)
   if add(G,y):queue.append(y)
 print('global',len(G),'membership',[reduce(G,1^(1<<c))==0 for c in range(1,C)],flush=True)
if __name__=='__main__':main(int(sys.argv[1]))
