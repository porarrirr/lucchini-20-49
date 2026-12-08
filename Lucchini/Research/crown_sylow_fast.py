"""Exact Z/4 relation module for P=(F4^2)^2 ⋊ U_2(F4).
Uses conjugacy representatives, independent module generators, and Schreier cycles.
"""
import time
from collections import deque
import crown_sylow_mod4 as m
N,d,S,ix,word,right,prod=m.N,m.d,m.S,m.ix,m.word,m.right,m.prod
D=m.D
E=N*d
full_edge=[[1<<(g*d+j) for j in range(d)] for g in range(N)]
mask=sum(1<<e for e in ix)
def compress(v):
    v &= mask;out=0
    while v:
        b=v&-v;out|=1<<ix[b.bit_length()-1];v^=b
    return out

def fullpath(g,w):
    a=(0,0)
    for j in w:
        a=m.add(a,(full_edge[g][j],0));g=right[g][j]
    return g,a

def cyc(x,g,j):
    a=prod(x,g)
    _,r=fullpath(x,word[g]);_,s=fullpath(x,word[right[g][j]])
    return m.add(m.add(r,(full_edge[a][j],0)),m.neg(s))

perms=[[1<<(prod(s,g)*d+j) for g in range(N) for j in range(d)] for s in S]
def perm(v,p):
    out=0
    while v:
        b=v&-v;out|=p[b.bit_length()-1];v^=b
    return out

class ModuleSpan(m.Span):
    def __init__(self):super().__init__();self.queue=deque()
    def submit(self,a):
        old=len(self.odd);self.add((compress(a[0]),compress(a[1])))
        if len(self.odd)>old:self.queue.append(a)
    def close(self):
        while self.queue:
            l,h=self.queue.popleft()
            for p in perms:self.submit((perm(l,p),perm(h,p)))

def main():
    t=time.monotonic();sp=ModuleSpan()
    bad=[q for q in range(N) if not m.good(q)]
    invol=[q for q in bad if q and prod(q,q)==0]
    order4=[q for q in bad if prod(q,q)!=0]
    for s in S:
        for e in ix:
            g,j=divmod(e,d)
            sp.eadd(m.translated_cycle(s,g,j)[0]^m.translated_cycle(0,g,j)[0])
    for q in invol:
        _,a=m.path(0,word[q]*4);sp.eadd(a[1])
    _,a=m.path(0,word[65]*4);assert a[0]==0 and m.good(65);target=a[1]
    print('initial',sp.status(),'target killed',sp.contains_even(target),flush=True)
    remaining=set(order4);reps=[]
    while remaining:
        q=min(remaining);reps.append(q)
        remaining-={prod(prod(g,q),prod(prod(g,g),g)) for g in range(N)}
    assert len(reps)==45
    for i,q in enumerate(reps):
        _,a=fullpath(0,word[q]*4);sp.submit(a);sp.close()
        if i%5==4:print('loops',i+1,sp.status(),'target killed',sp.contains_even(target),'time',time.monotonic()-t,flush=True)
    print('after loops',sp.status(),'target killed',sp.contains_even(target),flush=True)
    for i,q in enumerate(reps):
        qs=[0,q,prod(q,q),prod(prod(q,q),q)]
        free=[e for e,c in ix.items() if c not in sp.odd]
        for e in free:
            g,j=divmod(e,d);a=(0,0)
            for b in qs:a=m.add(a,cyc(b,g,j))
            sp.submit(a)
        sp.close()
        print('norms',i+1,sp.status(),'target killed',sp.contains_even(target),'time',time.monotonic()-t,flush=True)
        if sp.contains_even(target):break
    print('FINAL',sp.status(),'target killed',sp.contains_even(target),'time',time.monotonic()-t,flush=True)
if __name__=='__main__':main()
