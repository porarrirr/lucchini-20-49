"""Exact local mod-4 relation lattice for the Sylow subgroup in Q.

Rows are pairs (l,h) of integer bitsets representing l+2h modulo four.
The directed Cayley graph is the covering graph of a bouquet of six circles.
See research/strategies/sl2-4-abelian-kernel-induced-exclusion.md.
"""
import time

def local_basis():
    # W=(a,b,c,d) in F4, upper unipotent t. encode W in low 8 bits, t high 2.
    M=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    def mul(x,y):
     t=x>>8; b=(y>>2)&3; d=(y>>6)&3
     return x^y^M[t][b]^(M[t][d]<<4)
    def inv(x): return x^M[x>>8][(x>>2)&3]^(M[x>>8][(x>>6)&3]<<4)
    def good(x):
     if x>>8:return False
     a,b,c,d=((x>>(2*i))&3 for i in range(4))
     return M[a][d]!=M[b][c]
    # n=512 subgroup single t, 1024 full.
    n=1024
    s=[4,8,64,128,256]+([512] if n==1024 else [])
    r=len(s); E=n*r
    assert all(mul(x,y)<n for x in range(n) for y in s)
    # BFS paths encoded lists of labels; directed positive edge (v,j)
    words=[None]*n; paths=[None]*n; words[0]=();paths[0]=(); queue=[0]
    for u in queue:
     for j,g in enumerate(s):
      v=mul(u,g)
      if words[v] is None:
       words[v]=words[u]+(j,);paths[v]=paths[u]+(u*r+j,);queue.append(v)
    assert len(queue)==n
    # use directed edge space over Z/4; fundamental loops generate entire integral cycle lattice.
    def add(a,b):
     l,h=a; m,k=b;return l^m,h^k^(l&m)
    def neg(a):l,h=a;return l,h^l
    def from_edges(es):
     l=h=0
     for e in es:
      t=1<<e; h^=l&t;l^=t
     return l,h
    # Gaussian basis odd pivots, and separate basis for pure even rows
    odd={};even={}
    def even_add(x):
     while x:
      p=x.bit_length()-1
      if p not in even:even[p]=x;return True
      x^=even[p]
     return False
    def even_has(x):
     while x:
      p=x.bit_length()-1
      if p not in even:return False
      x^=even[p]
     return True
    def insert(a):
     l,h=a
     while l:
      p=l.bit_length()-1
      if p not in odd:
       if (h>>p)&1:h^=l
       odd[p]=(l,h);even_add(l);return
      m,k=odd[p]; # subtract pivot if coefficient 1; add if coefficient 3
      if not (h>>p)&1:k^=m
      h^=k^(l&m);l^=m
     even_add(h)
    def loop(w,start,reps):
     u=start; es=[]
     for _ in range(reps):
      for j in w:es.append(u*r+j);u=mul(u,s[j])
     assert u==start
     return from_edges(es)
    # x = (e1,e2) encoding 1+64
    x=65
    assert good(x)
    target=loop(words[x],0,4);assert target[0]==0
    print('n',n,'edges',E,'good',sum(map(good,range(n))), 'target',target[1].bit_count(),flush=True)
    # conjugacy reps; representatives of bad elements (all 2-elements)
    seen=set();reps=[]
    for q in range(n):
     if good(q) or q in seen:continue
     conj={mul(mul(v,q),inv(v)) for v in range(n)};seen.update(conj);reps.append(q)
    print('bad classes',len(reps),flush=True)
    # all q and translations not needed: reps and all start vertices suffice for chosen lift and its translates; other lifts addressed by norms.
    start=time.time()
    # first powers of reps, all translates, order 4 first
    reps.sort(key=lambda q:mul(q,q)==0)
    for i,q in enumerate(reps):
     if q==0:continue
     for u in range(n):
      if u>mul(u,q):continue # order2 or4 orbit dedup
      v=mul(u,q);v=mul(v,q)
      if u>v or u>mul(v,q):continue
      insert(loop(words[q],u,4))
     if i%10==0 or i==len(reps)-1:print('power',i,q,len(odd),len(even),round(time.time()-start,2),flush=True)
     if even_has(target[1]):raise AssertionError('unexpected local exclusion by powers')
    # norm rows, use basis of A consisting of tree cycles path(0,u)+edge-path(0,ug).
    # Left translations replace each vertex v by q*v.
    # build sparse signed cycles
    cycles=[]
    for u in range(n):
     for j,g in enumerate(s):
      v=mul(u,g); e=u*r+j
      if paths[v]==paths[u]+(e,):continue
      pos=paths[u]+(e,);minus=paths[v];cycles.append((pos,minus))
    print('cycles',len(cycles),flush=True)
    # Because power rows are P-invariant, select generators modulo D0+2A.
    low={p:v[0] for p,v in odd.items()}; chosen=[]
    for pos,minus in cycles:
     z=from_edges(pos+minus)[0]
     while z:
      p=z.bit_length()-1
      if p not in low:
       low[p]=z;chosen.append((pos,minus));break
      z^=low[p]
    assert len(low)==len(cycles)
    print('cycle generators modulo power rows',len(chosen),flush=True)
    cycles=chosen
    initial_odd=set(odd);initial_even=set(even)
    # Norms for conjugacy representatives; the final P-closure handles all conjugates.
    for i,q in enumerate(reps):
     if q==0:continue
     q2=mul(q,q);q3=mul(q2,q)
     for pos,minus in cycles:
      if q2==0:
       v=0
       for e in pos+minus:
        u,j=divmod(e,r); v^=(1<<e)^(1<<(mul(q,u)*r+j))
       even_add(v)
      else:
       p=from_edges(mul(t,e//r)*r+e%r for t in (0,q,q2,q3) for e in pos)
       m=from_edges(mul(t,e//r)*r+e%r for t in (0,q,q2,q3) for e in minus)
       insert(add(p,neg(m)))
     if i%5==0 or i==len(reps)-1: print('norm',i,q,len(odd),len(even),round(time.time()-start,2),flush=True)
     if even_has(target[1]):raise AssertionError('unexpected local exclusion by norms')
    # P-invariant closure of the lattice. Translation of an integral edge cycle is
    # simply the same directed edge labels at left-translated vertices.
    from collections import deque
    # At this point all odd and pure even rows are independent generators of the lattice.
    work=deque([(l,h) for p,(l,h) in odd.items() if p not in initial_odd]+[(0,v) for p,v in even.items() if p not in initial_even])
    # Translations by generators, using byte tables to avoid repeated bit scans.
    # precompute row mapping by 8-bit chunks; use 4-bit chunks for memory.
    perms=[]
    for g in s:
     perm=[1<<(mul(g,e//r)*r+e%r) for e in range(E)]
     tab=[]
     for k in range(0,E,4):
      t=[0]*16
      for j in range(1,16):
       b=j&-j; i=b.bit_length()-1
       t[j]=t[j^b] | (perm[k+i] if k+i<E else 0)
      tab.append(t)
     perms.append(tab)
    def translate(z,tab):
     # iterate nonzero bytes (avoid repeated big-int shifts)
     raw=z.to_bytes((E+7)//8,'little');v=0
     for k,b in enumerate(raw):
      if b:v|=tab[2*k][b&15]|(tab[2*k+1][b>>4] if 2*k+1<len(tab) else 0)
     return v
    # A translated basis vector that adds any rank contributes new independent rows.
    # Monitor the newly inserted pivots by wrapping insert and even_add.
    old_insert=insert
    old_even_add=even_add
    def even_add(z):
     p=len(even);ans=old_even_add(z)
     if len(even)>p:work.append((0,next(reversed(even.values()))))
     return ans
    def insert(a):
     p=len(odd);old_insert(a)
     if len(odd)>p:work.append(next(reversed(odd.values())))
    i=0
    while work:
     l,h=work.popleft()
     for tab in perms:insert((translate(l,tab),translate(h,tab)))
     i+=1
     if i%1000==0:print('closure',i,len(work),len(odd),len(even),round(time.time()-start,2),flush=True)
     if even_has(target[1]):raise AssertionError('unexpected local exclusion by closure')
    print('EXACT survives',len(odd),len(even),round(time.time()-start,2),flush=True)
    return odd,even,paths,words,s,x
