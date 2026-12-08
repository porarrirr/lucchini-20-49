#!/usr/bin/env python3
"""Direct orbit-cycle test of the global order-four constraints."""
import crown_global_local_chars as M
B=M.B;n=B.n;d=B.d;l=M.l;p=M.pcount
low=[];high=[]
for a,b in zip(M.cl,M.ch):
 L=H=0
 for i,c in enumerate(M.low):
  v=M.val(a,b,c)
  if v&1:L|=1<<i
  if v&2:H|=1<<i
 low.append(L);high.append(H)
pu=M.cp
want=sum(((M.target_lo&c).bit_count()&1)<<(p+i) for i,c in enumerate(M.low))
assert want
basis={}
def push(x):
 while x:
  j=x.bit_length()-1
  if j in basis:x^=basis[j]
  else:basis[j]=x;return
def contains(x):
 while x:
  j=x.bit_length()-1
  if j not in basis:return False
  x^=basis[j]
 return True
g=B.inv(B.reps[1]);gi=B.inv(g)
cyclic=[]
for a in range(1,1024):
 a2=B.lm(a,a)
 if not a2:continue
 a3=B.lm(a2,a)
 if a>a3:continue
 q=B.mul(B.mul(g,B.T[a]),gi);cyclic.append((a,q))
print('direct check starts, pure generators',p,'low directions',l,'cyclic',len(cyclic),flush=True)
for k,(a,q) in enumerate(cyclic,1):
 q2=B.mul(q,q);q3=B.mul(q2,q)
 orbit=[-1]*n;verts=[]
 for x in range(n):
  if orbit[x]>=0:continue
  ids=(x,B.mul(q,x),B.mul(q2,x),B.mul(q3,x));j=len(verts)
  assert len(set(ids))==4 and all(orbit[y]<0 for y in ids)
  for y in ids:orbit[y]=j
  verts.append(ids)
 s=len(verts);assert s==3840
 R=[];A=[];H=[];P=[]
 for ids in verts:
  for j in range(d):
   R.append(orbit[B.R[ids[0]][j]])
   al=ah=ap=0
   for x in ids:
    e=x*d+j;al,ah=M.add(al,ah,low[e],high[e]);ap^=pu[e]
   A.append(al);H.append(ah);P.append(ap)
 par=[False]*s;par[0]=True;Q=[0];pl=[0]*s;ph=[0]*s;pp=[0]*s
 for x in Q:
  for j in range(d):
   e=x*d+j;y=R[e]
   if not par[y]:
    par[y]=True;Q.append(y);pl[y],ph[y]=M.add(pl[x],ph[x],A[e],H[e]);pp[y]=pp[x]^P[e]
 assert len(Q)==s
 for e,y in enumerate(R):
  x=e//d;l0,h0=M.add(A[e],H[e],pl[x],ph[x]);l0,h0=M.add(l0,h0,pl[y],ph[y]^pl[y]);assert l0==0
  push((P[e]^pp[x]^pp[y])|(h0<<p))
 print('direct cyclic',k,'local element',a,'rank',len(basis),'killed',contains(want),flush=True)
 if contains(want):print('DIRECT GLOBAL MOD4 TARGET KILLED',flush=True);break
else:print('DIRECT GLOBAL MOD4 TARGET SURVIVES',flush=True)
