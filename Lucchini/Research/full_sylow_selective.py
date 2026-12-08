"""Exact binary relation-module calculation for the full Sylow 2 subgroup.
Adapted from PR #17; no GAP or Lean dependency.
"""
from collections import deque
from time import perf_counter
import sys

def mul(a,b):
    c=0
    while b:
        if b&1:c^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return c
M=[[mul(a,b) for b in range(4)] for a in range(4)]
def det(u,v):return M[u&3][v>>2]^M[u>>2][v&3]
def tr(a):return a^M[a][a]
def act(t,u):return u^M[t][u>>2]
class Basis:
    def __init__(self):self.b={}
    def add(self,v):
        while v:
            i=v.bit_length()-1
            if i not in self.b:self.b[i]=v;return True
            v^=self.b[i]
        return False
    def full(self,v):
        out=0
        while v:
            i=v.bit_length()-1
            if i in self.b:v^=self.b[i]
            else:out^=1<<i;v^=1<<i
        return out

def bits(v):
    while v:
        b=v&-v;yield b.bit_length()-1;v^=b

def check(center_bits=1,full=True,return_data=False):
    start=perf_counter(); n=256<<center_bits; N=n*(4 if full else 2); cproj=tr if center_bits==1 else lambda z:z
    def pmul(x,y):return x^y^(cproj(det(x&15,y>>4&15))<<8)
    def alpha(t,x):return act(t,x&15)|(act(t,x>>4&15)<<4)|(x&~255)
    def gmul(x,y):return pmul(x&(n-1),alpha(x//n,y&(n-1)))|((x^y)&~(n-1))
    gens=[4,8,64,128,n]+([2*n] if full else []);d=len(gens)
    nxt=[[gmul(x,g) for g in gens] for x in range(N)]
    left=[[gmul(g,x) for x in range(N)] for g in gens]
    words=[None]*N;words[0]=();paths=[0]*N;todo=deque([0])
    while todo:
        x=todo.popleft()
        for j,y in enumerate(nxt[x]):
            if words[y] is None:
                words[y]=words[x]+(j,);paths[y]=paths[x]^(1<<(d*x+j));todo.append(y)
    assert all(w is not None for w in words)
    bad=[g for g in range(n,N) if gmul(g,g)!=0];good=[g for g in range(n) if pmul(g,g)!=0]
    def loop(g,x):
        s=set();a=x
        for j in words[g]*4:
            e=d*x+j
            if e in s:s.remove(e)
            else:s.add(e)
            x=nxt[x][j]
        assert x==a
        return tuple(sorted(s))
    def pack(s):return sum(1<<e for e in s)
    B=Basis();todo=deque()
    def add(s):
        if B.add(pack(s)):todo.append(s)
    for g in bad:add(loop(g,0))
    while todo:
        s=todo.popleft()
        for L in left:add(tuple(d*L[e//d]+e%d for e in s))
    print('N',N,'d',d,'bad',len(bad),'good',len(good),'bad loop rank',len(B.b),'time',perf_counter()-start,flush=True)
    C=Basis()
    for x in range(N):
        for j,y in enumerate(nxt[x]):C.add(B.full(paths[x]^paths[y]^(1<<(d*x+j))))
    cb=list(C.b.values());idx={v.bit_length()-1:i for i,v in enumerate(cb)};k=len(cb)
    assert k+len(B.b)==1+(d-1)*N
    def coord(v):
        v=B.full(v);r=0
        while v:
            i=v.bit_length()-1;j=idx[i];r^=1<<j;v^=cb[j]
        return r
    def translate(v,g):return sum(1<<(d*gmul(g,e//d)+e%d) for e in bits(v))
    mats=[[coord(translate(v,g)) for v in cb] for g in gens]
    def lin(M,v):
        r=0
        for i in bits(v):r^=M[i]
        return r
    def action(g,v):
        for j in reversed(words[g]):v=lin(mats[j],v)
        return v
    remaining=set(bad);reps=[]
    while remaining:
        g=min(remaining);reps.append(g);remaining.remove(g);todo=deque([g])
        while todo:
            x=todo.popleft()
            for z in gens:
                y=gmul(z,gmul(x,z))
                if y in remaining:remaining.remove(y);todo.append(y)
    print('quotient dim',k,'bad conjugacy classes',len(reps),flush=True)
    D=Basis();todo=deque()
    def add(v):
        if D.add(v):todo.append(v)
    for g in reps:
        for i in range(k):
            x=1<<i;y=action(g,x);z=action(g,y);t=action(g,z)
            add(x^y^z^t)
    while todo:
        x=todo.popleft()
        for M in mats:add(lin(M,x))
    survivors=[g for g in good if D.full(coord(pack(loop(g,0))))]
    print('norm rank',len(D.b),'remaining dim',k-len(D.b),'good survivors',len(survivors),'time',perf_counter()-start,flush=True)
    if return_data:
        assert not D.b
        return locals()
    return len(B.b),k,len(reps),len(D.b),len(survivors)
if __name__=='__main__':
    print(sys.version)
    print(check(1,'--single' not in sys.argv))
