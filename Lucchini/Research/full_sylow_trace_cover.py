"""Exact elementary-abelian cover of the full Sylow of trace determinant extension (PR #17). Python standard library; no GAP library search."""
from collections import deque
from time import perf_counter
import sys

def mul(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return r

def det(u,v):return mul(u&3,v>>2)^mul(u>>2,v&3)
def tr(x):return x^mul(x,x)
def act(a,u):return u^mul(a,u>>2)
def gmul(x,y):
    a=x>>9; b=y>>9
    u=x&15;v=x>>4&15;c=x>>8&1
    r=act(a,y&15);s=act(a,y>>4&15);e=y>>8&1
    return (u^r)|((v^s)<<4)|((c^e^tr(det(u,s)))<<8)|((a^b)<<9)

def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b

class Basis:
    def __init__(self):self.b={};self.mask=0
    def normal(self,v):
        while v&self.mask:
            p=(v&self.mask).bit_length()-1;v^=self.b[p]
        return v
    def add(self,v):
        v=self.normal(v)
        if not v:return False
        p=v.bit_length()-1;self.b[p]=v;self.mask|=1<<p;return True

def main():
    start=perf_counter();N=2048;gens=[4,8,64,128,512,1024];d=len(gens)
    assert all(gmul(g,g)==0 for g in gens)
    nxt=[[gmul(x,g) for g in gens] for x in range(N)]
    words=[None]*N;words[0]=();paths=[0]*N;todo=deque([0])
    while todo:
        x=todo.popleft()
        for j,y in enumerate(nxt[x]):
            if words[y] is None:
                words[y]=words[x]+(j,);paths[y]=paths[x]^(1<<(d*x+j));todo.append(y)
    assert all(w is not None for w in words)
    sq=[gmul(g,g) for g in range(N)]
    assert all(sq[sq[g]]==0 for g in range(N))
    bad=[g for g in range(512,N) if sq[g]];good=[g for g in range(512) if sq[g]]
    assert len(bad)==1440 and len(good)==240
    def classes(elements):
        left=set(elements);reps=[]
        while left:
            g=min(left);left.remove(g);reps.append(g);todo=deque([g])
            while todo:
                x=todo.popleft()
                for z in gens:
                    y=gmul(z,gmul(x,z))
                    if y in left:left.remove(y);todo.append(y)
        return reps
    reps=classes(bad)
    print('bad classes',len(reps),flush=True)
    def loop(g,x):
        v=0;a=x
        for j in words[g]*4:
            v^=1<<(d*x+j);x=nxt[x][j]
        assert x==a
        return v
    B=Basis();rows=0
    for g in reps:
        g3=gmul(sq[g],g)
        for x in range(N):
            if x==min(x,gmul(x,g),gmul(x,sq[g]),gmul(x,g3)):
                B.add(loop(g,x));rows+=1
    print('loop rows',rows,'rank',len(B.b),'seconds',perf_counter()-start,flush=True)
    C=Basis()
    for x in range(N):
        for j,y in enumerate(nxt[x]):C.add(B.normal(paths[x]^paths[y]^(1<<(d*x+j))))
    cb=list(C.b.values());idx={v.bit_length()-1:i for i,v in enumerate(cb)};k=len(cb)
    assert k+len(B.b)==1+(d-1)*N
    print('quotient dimension',k,flush=True)
    def coord(v):
        v=B.normal(v);r=0
        while v:
            i=v.bit_length()-1;j=idx[i];r^=1<<j;v^=cb[j]
        return r
    perms=[[d*gmul(g,x)+j for x in range(N) for j in range(d)] for g in gens]
    def translate(v,perm):
        r=0
        for e in bits(v):r^=1<<perm[e]
        return r
    mats=[[coord(translate(v,perm)) for v in cb] for perm in perms]
    print('action matrices',perf_counter()-start,flush=True)
    def lin(M,v):
        r=0
        for i in bits(v):r^=M[i]
        return r
    def action(g,v):
        for j in reversed(words[g]):v=lin(mats[j],v)
        return v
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
    survivors=[g for g in good if D.normal(coord(loop(g,0)))]
    print('norm rank',len(D.b),'remaining dim',k-len(D.b),'good loops surviving',len(survivors),'seconds',perf_counter()-start,flush=True)
    assert (len(reps), rows, len(B.b), k, len(D.b), len(survivors)) == (45,23040,9459,782,424,240)
    print('Python',sys.version.split()[0],flush=True)
if __name__=='__main__':main()
