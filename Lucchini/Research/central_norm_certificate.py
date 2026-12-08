#!/usr/bin/env python3
"""Exact group-ring certificates that all central directions are in bad norm ideal."""
from itertools import product
from time import monotonic
import json

def run(center_bits):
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
 h=(1,1,0,1)
 def mul(g,k):
  a,b=g&(p-1),k&(p-1);hbit=g//p;j=k//p
  v=act(h,b) if hbit else b;w=a&255
  return (w^(v&255))|(((a>>8)^(v>>8)^f(det(w&15,(v>>4)&15)))<<8)|((hbit^j)*p)
 def red(v,B):
  while v:
   j=v.bit_length()-1
   if j not in B:return v
   v^=B[j][0]
  return 0
 def add(v,B,src,tag):
  z=red(v,B)
  if not z:return
  pr=1<<len(src);src.append(tag)
  while v:
   j=v.bit_length()-1
   if j not in B:B[j]=(v,pr);return
   r,t=B[j];v^=r;pr^=t
 def support(v):
  while v:
   b=v&-v;yield b.bit_length()-1;v^=b
 B={};src=[]
 for b in range(p,2*p):
  bb=mul(b,b)
  if not bb or b>mul(bb,b):continue
  for x in range(p):
   z=mul(bb,x)
   if x<z:add((1<<x)^(1<<mul(b,x))^(1<<z)^(1<<mul(b,z)),B,src,(b,x))
 L=[(v,pr) for j,(v,pr) in B.items() if j<p]
 C={};src2=[]
 def translate(v,a):return sum(1<<act(a,j) for j in support(v))
 targets=[1^(1<<(256*c)) for c in range(1,1<<center_bits)]
 for a in H:
  for i,(v,pr) in enumerate(L):add(translate(v,a),C,src2,(a,i))
  if all(not red(c,C) for c in targets):break
 assert all(not red(c,C) for c in targets)
 def matmul(a,b):return tuple(fm(a[2*i],b[j])^fm(a[2*i+1],b[j+2]) for i in range(2) for j in range(2))
 def inv(a):return (a[3],a[1],a[2],a[0])
 hidx={a:i for i,a in enumerate(H)};e=hidx[(1,0,0,1)]
 outputs=[]
 for c,target in enumerate(targets,1):
  v=target;pr=0
  while v:
   j=v.bit_length()-1;r,t=C[j];v^=r;pr^=t
  terms=set()
  for i in support(pr):
   a,k=src2[i]
   for j in support(L[k][1]):
    b,x=src[j];term=(hidx[a],b,x)
    if term in terms:terms.remove(term)
    else:terms.add(term)
  # Direct check as a symmetric difference of actual global group elements.
  actual=set()
  for ai,b,x in terms:
   a=H[ai];hh=hidx[matmul(matmul(a,h),inv(a))];cur=x
   for _ in range(4):
    g=(act(a,cur&(p-1)),hh if cur//p else e)
    if g in actual:actual.remove(g)
    else:actual.add(g)
    cur=mul(b,cur)
   assert cur==x
  assert actual=={(0,e),(256*c,e)},actual
  outputs.append([c,sorted(terms)])
  print('PASS center',center_bits,'c',c,'terms',len(terms),'local rank',len(B),'global intersection rank',len(C),'seconds',round(monotonic()-start,3),flush=True)
 with open(f'central_norm_certificate_{center_bits}.json','w') as out:json.dump(outputs,out,separators=(',',':'))
if __name__=='__main__':run(1);run(2)
