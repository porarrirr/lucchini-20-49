"""Exact Z/4 relation-module checks for local ASL2(4) crown subgroups."""
import sys,time
# F4 = F2[t]/(t^2+t+1), represented by 0,1,2,3
M=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
I=(1,0,0,1); Z=(0,0,0,0); one=(Z,I)
def mm(A,B):
 a,b,c,d=A;e,f,g,h=B
 return (M[a][e]^M[b][g],M[a][f]^M[b][h],M[c][e]^M[d][g],M[c][f]^M[d][h])
def mul(q,r):
 w,h=q;v,k=r;hv=mm(h,v)
 return (tuple(a^b for a,b in zip(w,hv)),mm(h,k))
def det(w):return M[w[0]][w[3]]^M[w[1]][w[2]]
def base(w):return (w,I)
def comp(h):return (Z,h)
def add(a,b):
 l,h=a; L,H=b;return (l^L,h^H^(l&L))
def neg(a):return (a[0],a[0]^a[1])
class Span:
 def __init__(self):self.u={};self.e={}
 def even(self,h):
  while h:
   i=(h&-h).bit_length()-1
   if i not in self.e:self.e[i]=h;return
   h^=self.e[i]
 def reduce(self,a):
  while a[0]:
   i=(a[0]&-a[0]).bit_length()-1
   if i not in self.u:return a
   b=self.u[i];a=add(a,b if (a[1]>>i)&1 else neg(b))
  return a
 def insert(self,a):
  a=self.reduce(a)
  if a[0]:
   i=(a[0]&-a[0]).bit_length()-1
   if (a[1]>>i)&1:a=neg(a)
   self.u[i]=a;self.even(a[0])
  else:self.even(a[1])
 def dual_even(self,a):
  # Find a Z/4-linear functional annihilating all rows and
  # evaluating to 2 on the even nonmember a.
  assert a[0]==0
  v=a[1]
  for i,b in sorted(self.e.items()):
   if (v>>i)&1:v^=b
  assert v
  f0=v&-v
  for i,b in sorted(self.e.items(),reverse=True):
   if (b&f0).bit_count()%2:f0^=1<<i
  f1=0
  for i,(l,h) in sorted(self.u.items(),reverse=True):
   z=((l&f0).bit_count()+2*(h&f0).bit_count())%4
   assert z%2==0
   if (z//2+(l&f1).bit_count())%2:f1^=1<<i
  return f0,f1
 def contains(self,a):
  l,h=self.reduce(a)
  if l:return False
  while h:
   i=(h&-h).bit_length()-1
   if i not in self.e:return False
   h^=self.e[i]
  return True

def run(gens, name):
 ts=time.monotonic(); n=len(gens); G=[one]; idx={one:0}; paths=[[]];tree=set(); edges=[]
 for i,g in enumerate(G):
  line=[]
  for j,s in enumerate(gens):
   v=mul(g,s)
   if v not in idx:
    idx[v]=len(G);G.append(v);paths.append(paths[i]+[(i,j,1)]);tree.add((i,j))
   line.append(idx[v])
  edges.append(line)
 coord={}; loops=[]
 for i,line in enumerate(edges):
  for j,k in enumerate(line):
   if (i,j) not in tree:
    coord[i,j]=len(loops);loops.append(paths[i]+[(i,j,1)]+[(a,b,-c) for a,b,c in reversed(paths[k])])
 # left translate a closed chain into coordinates in the cycle basis
 def chain(p,starts):
  lo=hi=0
  for tr in starts:
   for i,j,sign in p:
    k=coord.get((tr[i],j))
    if k is not None:
     bit=1<<k
     if lo&bit:hi^=bit
     lo^=bit
     if sign<0:hi^=bit
  return lo,hi
 def translate(q):return [idx[mul(q,g)] for g in G]
 # target good w0 is the identity matrix in the base
 w0=base(I); assert w0 in idx
 q=w0; powers=[one,q,one,q]; target=chain(paths[idx[q]],[translate(r) for r in powers]); assert target[0]==0 and target[1]
 S=Span();bad=[]
 for q in G:
  q2=mul(q,q);q4=mul(q2,q2)
  if q4==one and (q[1]!=I or det(q[0])==0) and q!=one:bad.append(q)
 print(name,'size',len(G),'rank',len(loops),'bad nonidentity',len(bad),flush=True)
 # each relation is t_q^4 and norm_q of every free-kernel abelian generator
 for z,q in enumerate(bad):
  q2=mul(q,q);q3=mul(q2,q);trs=[translate(r) for r in (one,q,q2,q3)]
  S.insert(chain(paths[idx[q]],trs))
  for p in loops:S.insert(chain(p,trs))
  if S.contains(target):
   print('MEMBER after',z+1,'bad elements; odd/even rank',len(S.u),len(S.e),'seconds',round(time.monotonic()-ts,2),flush=True);return True
 f0,f1=S.dual_even(target)
 def dot(a):
  l,h=a;return ((l&f0).bit_count()+2*(h&f0).bit_count()+2*(l&f1).bit_count())%4
 assert dot(target)==2
 for q in bad:
  q2=mul(q,q);q3=mul(q2,q);trs=[translate(r) for r in (one,q,q2,q3)]
  assert dot(chain(paths[idx[q]],trs))==0
  for p in loops:assert dot(chain(p,trs))==0
 print('NOT MEMBER; odd/even rank',len(S.u),len(S.e),'kernel C4,C2 ranks',len(loops)-len(S.e),len(S.e)-len(S.u),'seconds',round(time.monotonic()-ts,2),flush=True)
 print('dual certificate (low, high):',hex(f0),hex(f1),flush=True)
 return False

if __name__=='__main__':
 e11=base((1,0,0,0));e22=base((0,0,0,1))
 swap=comp((0,1,1,0)); upper=comp((1,1,0,1)); diag=comp((2,0,0,3))
 cases=[('binary base+swap',[e11,e22,swap]),
        ('binary cyclic-base+SL2(2)',[base(I),swap,upper]),
        ('triangular cyclic-base+A4',[base(I),upper,diag])]
 for i,(name,gens) in enumerate(cases):
  if len(sys.argv)==1 or str(i) in sys.argv[1:]:
   assert not run(gens,name)
