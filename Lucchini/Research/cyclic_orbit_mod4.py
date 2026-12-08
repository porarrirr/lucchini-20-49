#!/usr/bin/env python3
"""Exact global mod-4 relation membership, compressed by an odd cyclic subgroup."""
from itertools import product
from random import Random
from time import monotonic
import argparse,json

def certify(selected,target,output):
 # Independently replay only the rank-increasing inputs, tracking coefficients.
 def add(u,v):
  a,b=u;c,d=v;return a^c,b^d^(a&c)
 odd={};even={}
 def push2(v,p):
  while v:
   j=v.bit_length()-1
   if j not in even:even[j]=(v,p);return
   w,q=even[j];v^=w;p=add(p,q)
 for i,(desc,a,b) in enumerate(selected):
  p=(1<<i,0)
  while a:
   j=a.bit_length()-1
   if j not in odd:
    odd[j]=(a,b,p);push2(a,(0,p[0]));break
   c,d,q=odd[j];a,b=add((a,b),(c,d));p=add(p,q)
  else:push2(b,p)
 v=target;p=(0,0)
 while v:
  j=v.bit_length()-1;w,q=even[j];v^=w;p=add(p,q)
 out=[];v=(0,0)
 for i,(desc,a,b) in enumerate(selected):
  c=((p[0]>>i)&1)+2*((p[1]>>i)&1)
  if c:
   out.append([*desc,c])
   if c&1:v=add(v,(a,b))
   if c&2:v=add(v,(0,a))
 assert v==(0,target)
 with open(output,'w') as f:json.dump(out,f,separators=(',',':'))
 print('certificate',len(out),'terms',len(selected),'rank-increasing inputs',flush=True)

def run(limit=0,output='orbit_certificate.json'):
 start=monotonic()
 def fm(a,b):
  r=0
  while b:
   if b&1:r^=a
   b>>=1;a<<=1
   if a&4:a^=7
  return r
 f=[[fm(a,b) for b in range(4)] for a in range(4)]
 H=[(1,0,0,1)]+[h for h in product(range(4),repeat=4) if f[h[0]][h[3]]^f[h[1]][h[2]]==1 and h!=(1,0,0,1)]
 hi={h:i for i,h in enumerate(H)};assert len(H)==60
 def matmul(h,j):
  a,b,c,d=h;e,g,k,l=j
  return (f[a][e]^f[b][k],f[a][g]^f[b][l],f[c][e]^f[d][k],f[c][g]^f[d][l])
 hm=[[hi[matmul(h,j)] for j in H] for h in H]
 def act(h,v):
  a,b,c,d=h;x=v&3;y=v>>2
  return (f[a][x]^f[b][y])|((f[c][x]^f[d][y])<<2)
 ha=[[act(h,v&15)|(act(h,v>>4)<<4) for v in range(256)] for h in H]
 def mul(g,k):
  w,h=g&255,g>>8;v,j=k&255,k>>8
  return (w^ha[h][v])|(hm[h][j]<<8)
 def good(g):
  a,b,c,d=[(g>>(2*i))&3 for i in range(4)]
  return g<256 and f[a][d]!=f[b][c]
 x=65;y=hi[(0,1,1,1)]<<8;z=hi[(0,1,1,2)]<<8;gens=[x,y,z];d=3;n=15360
 nxt=[[mul(a,g) for g in gens] for a in range(n)]
 parent={0:None};todo=[0]
 for a in todo:
  for i,b in enumerate(nxt[a]):
   if b not in parent:parent[b]=(a,i);todo.append(b)
 assert len(todo)==n
 # C5\Q, left cosets. Its graph has rank 6145.
 orb5=[-1]*n;rep=[]
 for a in range(n):
  if orb5[a]>=0:continue
  b=a
  for _ in range(5):orb5[b]=len(rep);b=mul(z,b)
  assert b==a;rep.append(a)
 nn=len(rep);assert nn==3072
 qnxt=[[orb5[b] for b in nxt[a]] for a in rep];tree=set();seen={0};todo=[0]
 for a in todo:
  for i,b in enumerate(qnxt[a]):
   if b not in seen:seen.add(b);todo.append(b);tree.add((a,i))
 assert len(todo)==nn
 bits=[];m=0
 for a in range(nn):
  row=[]
  for i in range(d):
   if (a,i) in tree:row.append(0)
   else:row.append(1<<m);m+=1
  bits.append(row)
 bits=[bits[orb5[a]] for a in range(n)];assert m==6145
 # Exact Z/4 arithmetic with low-bit block elimination and an even subspace.
 odd={};even={};checks=None
 def add(u,v):
  a,b=u;c,e=v;return a^c,b^e^(a&c)
 def neg(u):a,b=u;return a,b^a
 def red2(v):
  while v:
   j=v.bit_length()-1
   if j not in even:break
   v^=even[j]
  return v
 def make_checks():
  nonlocal checks
  checks=[];ks=sorted(even)
  for j in range(m):
   if j in even:continue
   c=1<<j
   for k in ks:
    if (even[k]&c).bit_count()&1:c|=1<<k
   checks.append(c)
 def push2(v):
  if checks is not None and not any((v&c).bit_count()&1 for c in checks):return
  v=red2(v)
  if v:
   even[v.bit_length()-1]=v
   if checks is not None:make_checks()
 block=8;tables={};piv={}
 def getrow(k,t):
  cache=tables[k]
  if t in cache:return cache[t]
  j=t.bit_length()-1;u=odd[k*block+j]
  v=getrow(k,t^((u[0]>>(k*block))&piv[k]))
  r=add(u,v);cache[t]=r;return r
 def push(a,b):
  while a:
   j=a.bit_length()-1;k=j//block;sh=k*block;t=(a>>sh)&piv.get(k,0)
   if t:
    c,e=getrow(k,t);a,b=a^c,b^e^(a&c)
   if a>>sh:
    j=a.bit_length()-1;assert j//block==k and j not in odd
    if (b>>j)&1:b^=a
    odd[j]=(a,b);piv[k]=piv.get(k,0)|(1<<(j-sh));tables[k]={0:(0,0)};push2(a);return
  push2(b)
 selected=[]
 def record(row,desc):
  before=(len(odd),len(even));push(*row)
  if before!=(len(odd),len(even)):selected.append((desc,*row))
 def save():
  certify(selected,target,output)
 target=bits[0][0]^bits[x][0];assert target
 invol=[];four=[]
 for q in range(1,n):
  if good(q):continue
  q2=mul(q,q)
  if q2==0:invol.append(q)
  elif mul(q2,q2)==0 and q<mul(q2,q):four.append(q)
 assert len(invol)==315 and len(four)==1800
 # Full orbit cycle relations for a generating set of bad involutions;
 # their norms give 2(q-1)A for all q. Other involutions need constants only.
 cand=invol[:];Random(2049).shuffle(cand);sel=[];seen={0}
 for q in cand:
  if q in seen:continue
  sel.append(q);seen={0};todo=[0]
  for a in todo:
   for g in sel:
    b=mul(a,g)
    if b not in seen:seen.add(b);todo.append(b)
  if len(seen)==n:break
 assert len(seen)==n
 def cyc(order,q):
  orbit=[-1]*n;members=[]
  for a in range(n):
   if orbit[a]>=0:continue
   group=[];b=a
   for _ in range(order):orbit[b]=len(members);group.append(b);b=mul(q,b)
   assert b==a;members.append(group)
  paths=[None]*len(members);paths[0]=(0,0);todo=[0]
  for u in todo:
   for i in range(d):
    v=orbit[nxt[members[u][0]][i]];s=0
    for a in members[u]:s^=bits[a][i]
    ev=(s,0) if order==4 else (0,s);p=add(paths[u],ev)
    if paths[v] is None:paths[v]=p;todo.append(v)
    else:record(add(p,neg(paths[v])),(order,q,u,i))
  assert len(todo)==len(members)
 print('global',n,'compressed rank',m,'bad involutions',len(invol),'bad cyclic4',len(four),'selected involutions',sel,flush=True)
 for q in sel:
  cyc(2,q);print('invol gen',q,'even',len(even),'seconds',round(monotonic()-start,2),flush=True)
 for q in invol:
  a=q;word=[]
  while a:
   a,i=parent[a];word.append(i)
  a=0;s=0
  for i in word[::-1]*2:s^=bits[a][i];a=nxt[a][i]
  assert a==0;record((0,s),(2,q,-1,-1))
 print('all invol relations','even',len(even),'target',hex(red2(target)),'seconds',round(monotonic()-start,2),flush=True)
 if not red2(target):save();return True
 make_checks()
 zi=mul(mul(z,z),mul(z,z));assert mul(z,zi)==0
 reps=[]
 for q in four:
  rr=[];a=q
  for _ in range(5):
   rr.append(min(a,mul(mul(a,a),a)));a=mul(mul(z,a),zi)
  if q==min(rr):reps.append(q)
 assert len(reps)==360
 # A separating character c+2*d. It is computed by triangular
 # back-substitution and then verified directly against EVERY orbit graph.
 def solve():
  c=next((c for c in checks if (c&target).bit_count()&1),None)
  if c is None:return None
  dd=0
  for j in sorted(odd):
   a,b=odd[j];assert (a&c).bit_count()%2==0
   rhs=((a&c).bit_count()//2+(b&c).bit_count())&1
   if ((a&dd).bit_count()&1)!=rhs:dd|=1<<j
  assert (c&target).bit_count()&1
  return c,dd
 def weights_of(c,dd):
  return [[int(bool(b&c))+2*int(bool(b&dd)) for b in row] for row in bits]
 def violated(q,weights,cap=64):
  orbit=[-1]*n;members=[]
  for a in range(n):
   if orbit[a]>=0:continue
   group=[];b=a
   for _ in range(4):orbit[b]=len(members);group.append(b);b=mul(q,b)
   assert b==a;members.append(group)
  parent=[None]*len(members);pot=[-1]*len(members);pot[0]=0;todo=[0];bad=[]
  def edge(u,i):
   z=0
   for a in members[u]:z^=bits[a][i]
   return z,0
  def path(u):
   out=(0,0)
   while u:
    v,i=parent[u];out=add(out,edge(v,i));u=v
   return out
  for u in todo:
   for i in range(d):
    v=orbit[nxt[members[u][0]][i]]
    p=(pot[u]+sum(weights[a][i] for a in members[u]))&3
    if pot[v]<0:pot[v]=p;parent[v]=(u,i);todo.append(v)
    elif pot[v]!=p:
     bad.append((add(add(path(u),edge(u,i)),neg(path(v))),(4,q,u,i)))
     if len(bad)>=cap:return bad
  assert len(todo)==len(members)
  return bad
 # Dense initialization on a few cyclic subgroups. Then only add violated
 # equations, but repeat a complete pass until no relation is violated.
 for it,q in enumerate(reps[:5],1):
  cyc(4,q)
  if not red2(target):print('KILLED initial',it,flush=True);save();return True
  print('init',it,'unit',len(odd),'even',len(even),'seconds',round(monotonic()-start,2),flush=True)
 passes=0;updates=0
 while True:
  passes+=1;changes=0;sol=solve()
  if sol is None:print('KILLED',passes,'unit',len(odd),'even',len(even),flush=True);save();return True
  weights=weights_of(*sol)
  for it,q in enumerate(reps,1):
   bad=violated(q,weights)
   if bad:
    for row,desc in bad:record(row,desc)
    sol=solve()
    if sol is None:print('KILLED',passes,it,'unit',len(odd),'even',len(even),flush=True);save();return True
    weights=weights_of(*sol);changes+=1;updates+=1
   if it%30==0:print('pass',passes,'step',it,'changes',changes,'unit',len(odd),'even',len(even),'seconds',round(monotonic()-start,2),flush=True)
   if limit and it>=limit:return False
  print('pass complete',passes,'changes',changes,'total updates',updates,'seconds',round(monotonic()-start,2),flush=True)
  if changes==0:
   # Earlier involution constraints are in even; solve() verifies their parity.
   print('GLOBAL SURVIVES', 'unit',len(odd),'even',len(even),'target',hex(red2(target)),flush=True)
   print('c='+hex(sol[0]),flush=True);print('d='+hex(sol[1]),flush=True)
   return False
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--limit',type=int,default=0);p.add_argument('--output',default='orbit_certificate.json');a=p.parse_args();run(a.limit,a.output)
