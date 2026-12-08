#!/usr/bin/env python3
from time import monotonic
import argparse

def run(mode,limit):
 def fm(a,b):
  r=0
  while b:
   if b&1:r^=a
   b>>=1;a<<=1
   if a&4:a^=7
  return r
 tab=[[fm(a,b) for b in range(4)] for a in range(4)]
 def mul(g,k):
  w,h=g&255,g>>8;v,j=k&255,k>>8
  return w^v^tab[h][(v>>2)&3]^(tab[h][(v>>6)&3]<<4)^((h^j)<<8)
 def good(g):
  a,b,c,d=[(g>>(2*i))&3 for i in range(4)]
  return g<256 and tab[a][d]!=tab[b][c]
 w=65;gens=[w,4,8,128,256,512]
 if mode=='half':gens.remove(8)
 if mode=='small':gens=[w,4,64,256]
 d=len(gens);start=monotonic();queue=[0];seen={0};tree=set()
 for a in queue:
  for i,g in enumerate(gens):
   b=mul(a,g)
   if b not in seen:seen.add(b);queue.append(b);tree.add((a,i))
 elems=sorted(seen);n=len(elems);idx={a:i for i,a in enumerate(elems)}
 nxt=[[idx[mul(a,g)] for g in gens] for a in elems]
 bits=[];m=0
 for a in elems:
  row=[]
  for i in range(d):
   if (a,i) in tree:row.append(0)
   else:row.append(1<<m);m+=1
  bits.append(row)
 assert m==1+n*(d-1)
 odd={};even={}
 def add(u,v):
  a,b=u;c,e=v;return a^c,b^e^(a&c)
 def neg(u):a,b=u;return a,b^a
 def red2(v):
  while v:
   j=v.bit_length()-1
   if j not in even:break
   v^=even[j]
  return v
 checks=None
 def make_checks():
  nonlocal checks
  checks=[]
  for j in range(m):
   if j in even:continue
   c=1<<j
   for k in sorted(even):
    if (even[k]&c).bit_count()&1:c|=1<<k
   checks.append(c)
 def push2(v):
  if checks is not None and not any((v&c).bit_count()&1 for c in checks):return
  v=red2(v)
  if v:
   even[v.bit_length()-1]=v
   if checks is not None:make_checks()
 block=8; mask=(1<<block)-1; tables={};piv={}
 def getrow(k,t):
  cache=tables[k]
  if t in cache:return cache[t]
  j=t.bit_length()-1;u=odd[k*block+j]
  v=getrow(k,t^((u[0]>>(k*block))&piv[k]))
  r=add(u,v);cache[t]=r;return r
 def push(a,b):
  while a:
   j=a.bit_length()-1;k=j//block;sh=k*block
   t=(a>>sh)&piv.get(k,0)
   if t:
    c,e=getrow(k,t);a,b=a^c,b^e^(a&c)
   if a>>sh:
    j=a.bit_length()-1;assert j//block==k and j not in odd
    if (b>>j)&1:b^=a
    odd[j]=(a,b);piv[k]=piv.get(k,0)|(1<<(j-sh));tables[k]={0:(0,0)};push2(a);return
  push2(b)
 target=bits[idx[0]][0]^bits[idx[w]][0];assert target
 cs=[]
 for q in elems:
  if q==0 or good(q):continue
  q2=mul(q,q)
  if q2==0:cs.append((2,q))
  elif q<mul(q2,q):cs.append((4,q))
 cs.sort();print('mode',mode,'order',n,'generators',d,'rank',m,'cyclics',len(cs),flush=True)
 for it,(order,q) in enumerate(cs,1):
  if order==4 and checks is None:make_checks()
  orbit=[-1]*n;members=[]
  for j,a in enumerate(elems):
   if orbit[j]>=0:continue
   group=[];b=a
   for _ in range(order):
    k=idx[b];orbit[k]=len(members);group.append(k);b=mul(q,b)
   assert b==a;members.append(group)
  paths=[None]*len(members);paths[0]=(0,0);todo=[0]
  for u in todo:
   for i in range(d):
    v=orbit[nxt[members[u][0]][i]];z=0
    for a in members[u]:z^=bits[a][i]
    ev=(z,0) if order==4 else (0,z);p=add(paths[u],ev)
    if paths[v] is None:paths[v]=p;todo.append(v)
    else:push(*add(p,neg(paths[v])))
  assert len(todo)==len(members)
  if not red2(target):
   print('KILLED',it,'q',q,'order',order,'unit',len(odd),'even',len(even),'seconds',monotonic()-start,flush=True);return True
  if it%20==0 or it==len(cs):print('step',it,'unit',len(odd),'even',len(even),'seconds',round(monotonic()-start,2),flush=True)
  if limit and it>=limit:break
 print('NOT KILLED','processed',it,'total',len(cs),'residual',hex(red2(target)),flush=True);return False
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--mode',choices=['small','half','full'],default='full');p.add_argument('--limit',type=int,default=0);a=p.parse_args();run(a.mode,a.limit)
