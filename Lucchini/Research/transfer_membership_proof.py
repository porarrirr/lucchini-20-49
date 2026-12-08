#!/usr/bin/env python3
"""Generate and directly verify the mod-4 identity using cycle descriptors."""
from itertools import product
from pathlib import Path
from collections import Counter,defaultdict
import hashlib,sys

def run():
 q=4;bits=2;mask=3;wm=255
 def fm(a,b):
  r=0
  while b:
   if b&1:r^=a
   b>>=1;a<<=1
   if a&q:a^=7
  return r
 def enc(a,b,c,d):return a|(b<<2)|(c<<4)|(d<<6)
 I=(1,0,0,1)
 def mm(a,b):return tuple(fm(a[2*i],b[j])^fm(a[2*i+1],b[2+j]) for i in range(2) for j in range(2))
 hs=[I]+[h for h in product(range(q),repeat=4) if h!=I and fm(h[0],h[3])^fm(h[1],h[2])==1]
 hi={h:i for i,h in enumerate(hs)};ht=[[hi[mm(h,k)] for k in hs] for h in hs];acts=[]
 for a,b,c,d in hs:
  row=[]
  for w in range(wm+1):
   e,f,g,h=[(w>>(i*bits))&mask for i in range(4)]
   row.append(enc(fm(a,e)^fm(b,f),fm(c,e)^fm(d,f),fm(a,g)^fm(b,h),fm(c,g)^fm(d,h)))
  acts.append(row)
 def mul(a,b):
  h=a>>8;k=b>>8
  return ((a&wm)^acts[h][b&wm])|(ht[h][k]<<8)
 x=enc(1,0,0,1);gens=[x,hi[(0,1,1,1)]<<8,hi[(0,1,1,2)]<<8]
 d=len(gens);elems=[0];pos={0:0};tree=set();parents=[None];adj=[]
 for a in elems:
  row=[]
  for j,g in enumerate(gens):
   b=mul(a,g)
   if b not in pos:pos[b]=len(elems);elems.append(b);tree.add((pos[a],j));parents.append((pos[a],j))
   row.append(pos[b])
  adj.append(row)
 n=len(elems);m=n*d-n+1;edges=[];k=0
 assert n==15360 and m==30721
 for i in range(n):
  row=[]
  for j in range(d):
   if (i,j) in tree:row.append(0)
   else:row.append(1<<k);k+=1
  edges.append(row)
 assert k==m
 def good(a):
  if a>>8:return False
  e,f,g,h=[(a>>(i*bits))&mask for i in range(4)]
  return fm(e,h)!=fm(f,g)
 bad2=[];bad4=[]
 for a in elems:
  b=mul(a,a)
  if b==0 and a and not good(a):bad2.append(a)
  elif b and mul(b,b)==0 and a<mul(a,b):bad4.append(a)
 def add(u,v):a,b=u;c,d=v;return a^c,b^d^(a&c)
 def neg(u):a,b=u;return a,b^a
 def cycle_rows(a,order):
  left=[pos[mul(a,b)] for b in elems];orb=[-1]*n;reps=[];orbits=[]
  for i in range(n):
   if orb[i]>=0:continue
   r=len(reps);reps.append(i);o=[];v=i
   for _ in range(order):assert orb[v]<0;orb[v]=r;o.append(v);v=left[v]
   assert v==i;orbits.append(o)
  paths=[None]*len(reps);paths[0]=0;queue=[0]
  for i in queue:
   r=reps[i]
   for j in range(d):
    t=orb[adj[r][j]];e=0
    for v in orbits[i]:e^=edges[v][j]
    assert not paths[i]&e
    if paths[t] is None:paths[t]=paths[i]^e;queue.append(t)
    else:yield r,j,add((paths[i]|e,0),neg((paths[t],0)))
  assert len(queue)==len(reps)
 def selected_rows(a,order,selection):
  left=[pos[mul(a,b)] for b in elems];orb=[-1]*n;reps=[];orbits=[]
  for i in range(n):
   if orb[i]>=0:continue
   r=len(reps);reps.append(i);o=[];v=i
   for _ in range(order):assert orb[v]<0;orb[v]=r;o.append(v);v=left[v]
   assert v==i;orbits.append(o)
  parent=[None]*len(reps);parent[0]=(-1,-1);queue=[0]
  for i in queue:
   r=reps[i]
   for j in range(d):
    t=orb[adj[r][j]]
    if parent[t] is None:parent[t]=(i,j);queue.append(t)
  assert len(queue)==len(reps)
  def path_edge(i,j):
   z=0
   for v in orbits[i]:z^=edges[v][j]
   return (z,0)
  for (r,j),count in selection.items():
   i=orb[r];assert reps[i]==r and 0<=j<d
   t=orb[adj[r][j]];assert parent[t]!=(i,j)
   u=path_edge(i,j)
   while i:
    v,k=parent[i];u=add(u,path_edge(v,k));i=v
   while t:
    v,k=parent[t];u=add(u,neg(path_edge(v,k)));t=v
   for _ in range(count):yield u
 def ref(a):
  z=0;v=pos[a]
  while v:
   u,j=parents[v];z^=edges[pos[mul(a,elems[u])]][j];v=u
  return z
 target=edges[0][0]^edges[pos[x]][0];assert target
 bad4.sort(key=lambda a:(a&wm,a>>8))
 p=Path(__file__).parent
 def verify(rows):
  selected=defaultdict(Counter);total=(0,0);b2=set(bad2);b4=set(bad4)
  for order,a,r,j in rows:
   assert order in (2,4) and a in (b2 if order==2 else b4)
   if r==-1:
    assert order==2 and j==-1
    total=add(total,(0,ref(a)))
   else:
    assert 0<=r<n and 0<=j<d
    selected[order,a][(r,j)]+=1
  for (order,a),c in selected.items():
   for l,h in selected_rows(a,order,c):
    total=add(total,(0,l) if order==2 else (l,h))
  assert total==(0,target)
  print('EXACT MOD-4 IDENTITY VERIFIED',len(rows),'relations',flush=True)
 if len(sys.argv)>1:
  verify([tuple(map(int,l.split())) for l in Path(sys.argv[1]).read_text().splitlines()]);return
 original=[tuple(map(int,l.split())) for l in (p/'order4_proof.txt').read_text().splitlines()]
 selected=defaultdict(Counter)
 for k,r,j in original:selected[bad4[k]][(r,j)]+=1
 total=(0,0)
 for a,c in selected.items():
  for row in selected_rows(a,4,c):total=add(total,row)
 assert total[0]==0
 diff=total[1]^target
 print('order-four sum parity zero, difference weight',diff.bit_count(),flush=True)
 basis={};ids=[]
 def push2(z,rec):
  proof=0
  while z:
   j=z.bit_length()-1;r=basis.get(j)
   if r is None:
    basis[j]=(z,proof^(1<<len(ids)));ids.append(rec);return
   z^=r[0];proof^=r[1]
 chosen=[];subgroup={0}
 for a in bad2:
  if a in subgroup:continue
  chosen.append(a);queue=list(subgroup)
  for v in queue:
   for g in chosen:
    w=mul(v,g)
    if w not in subgroup:subgroup.add(w);queue.append(w)
  if len(subgroup)==n:break
 assert len(subgroup)==n
 for a in chosen:
  for r,j,(l,h) in cycle_rows(a,2):push2(l,(a,r,j))
  print('even generator',a,'rank',len(basis),flush=True)
 for a in bad2:push2(ref(a),(a,-1,-1))
 z=diff;proof=0
 while z:
  j=z.bit_length()-1;r=basis.get(j)
  assert r is not None,'difference not in involution span'
  z^=r[0];proof^=r[1]
 eproof=[ids[i] for i in range(len(ids)) if (proof>>i)&1]
 print('even certificate rows',len(eproof),flush=True)
 rows=[(4,bad4[k],r,j) for k,r,j in original]+[(2,a,r,j) for a,r,j in eproof]
 out=p/'global_membership_proof.txt'
 out.write_text(''.join(' '.join(map(str,r))+'\n' for r in rows))
 print('certificate',out,len(out.read_bytes()),hashlib.sha256(out.read_bytes()).hexdigest(),flush=True)
 verify(rows)
if __name__=='__main__':run()
