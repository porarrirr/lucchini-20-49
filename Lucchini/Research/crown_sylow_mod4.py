"""Exact Z/4 relation-module constraints for W ⋊ U_2(F4).
No external dependencies. Bit pairs represent coefficients modulo four.
"""
from collections import deque
import sys,time

def mul(a,b):
    c=0
    while b:
        if b&1:c^=a
        a<<=1
        if a&4:a^=7
        b>>=1
    return c
M=[[mul(a,b) for b in range(4)] for a in range(4)]
act=[[w ^ M[t][(w>>2)&3] ^ (M[t][(w>>6)&3]<<4) for w in range(256)] for t in range(4)]
def prod(a,b):
    return ((a^b)&768) | ((a&255)^act[a>>8][b&255])
def good(w):
    return w<256 and M[w&3][(w>>6)&3] != M[(w>>2)&3][(w>>4)&3]
N=1024
S=(4,8,64,128,256,512)
d=len(S)
right=[[prod(g,s) for s in S] for g in range(N)]
word=[None]*N;word[0]=();queue=deque([0]);tree=set()
while queue:
    g=queue.popleft()
    for j,h in enumerate(right[g]):
        if word[h] is None:
            word[h]=word[g]+(j,);queue.append(h);tree.add(g*d+j)
assert all(w is not None for w in word)
# A cycle is determined by its coefficients on non-tree edges.
ix={e:i for i,e in enumerate(e for e in range(N*d) if e not in tree)}
D=len(ix)
edge=[[1<<ix[g*d+j] if g*d+j in ix else 0 for j in range(d)] for g in range(N)]
def add(a,b):
    l,h=a; L,H=b
    return l^L,h^H^(l&L)
def neg(a):return a[0],a[1]^a[0]
def path(g,w):
    a=(0,0)
    for j in w:
        a=add(a,(edge[g][j],0));g=right[g][j]
    return g,a
class Span:
    """Odd-pivot Z/4 rows and an F2 basis for the even part."""
    def __init__(self):self.odd={};self.even={};self.count=0
    def eadd(self,v):
        while v:
            p=v.bit_length()-1
            if p not in self.even:self.even[p]=v;return
            v^=self.even[p]
    def add(self,a):
        l,h=a;self.count+=1
        while l:
            p=l.bit_length()-1
            if p not in self.odd:
                self.odd[p]=(l,h);self.eadd(l);return
            L,H=self.odd[p]
            h^=H^L^(l&L);l^=L
        self.eadd(h)
    def contains_even(self,v):
        while v:
            p=v.bit_length()-1
            if p not in self.even:return False
            v^=self.even[p]
        return True
    def status(self):return (self.count,len(self.odd),len(self.even))

def translated_cycle(x,g,j):
    a=prod(x,g)
    _,r=path(x,word[g]);_,s=path(x,word[right[g][j]])
    return add(add(r,(edge[a][j],0)),neg(s))

def main():
    t=time.monotonic();sp=Span()
    bad=[q for q in range(N) if not good(q)]
    invol=[q for q in bad if q and prod(q,q)==0]
    order4=[q for q in bad if prod(q,q)!=0]
    print('group',N,'rank',D,'good',N-len(bad),'bad involutions',len(invol),'bad order4',len(order4),flush=True)
    x=1|64
    assert good(x)
    end,a=path(0,word[x]*4);assert end==0 and a[0]==0
    target=a[1]
    for s in S:
        assert s in invol
        for e in ix:
            g,j=divmod(e,d)
            v=translated_cycle(s,g,j)[0] ^ translated_cycle(0,g,j)[0]
            sp.eadd(v)
    print('coinvariants',sp.status(),'target killed',sp.contains_even(target), 'time',time.monotonic()-t,flush=True)
    for q in invol:
        _,a=path(0,word[q]*4);assert a[0]==0;sp.eadd(a[1])
    print('involutions',sp.status(),'target killed',sp.contains_even(target), 'time',time.monotonic()-t,flush=True)
    for i,q in enumerate(order4):
        seen=set();w=word[q]*4
        for g in range(N):
            if g in seen:continue
            b=g
            for _ in range(4):seen.add(b);b=prod(b,q)
            assert b==g
            end,a=path(g,w);assert end==g
            sp.add(a)
        if i%30==29 or sp.contains_even(target):
            print('order4',i+1,sp.status(),'target killed',sp.contains_even(target),'time',time.monotonic()-t,flush=True)
        if sp.contains_even(target):
            print('CERTIFIED membership by subset of necessary relations',flush=True);return
    print('loop stage done',sp.status(),'target killed',sp.contains_even(target),flush=True)
    if '--norms' not in sys.argv:return
    for i,q in enumerate(order4):
        qs=[0,q,prod(q,q),prod(prod(q,q),q)]
        for e in ix:
            g,j=divmod(e,d);a=(0,0)
            for b in qs:a=add(a,translated_cycle(b,g,j))
            sp.add(a)
        if i%10==9 or sp.contains_even(target):print('norms',i+1,sp.status(),'target killed',sp.contains_even(target),'time',time.monotonic()-t,flush=True)
        if sp.contains_even(target):print('CERTIFIED membership',flush=True);return
    print('ALL constraints exhausted; target survives',sp.status(),flush=True)
if __name__=='__main__':main()
