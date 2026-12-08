"""Relation-module test for nonsplit local extensions; no GAP or Lean needed."""
from selective_order_eight import det,tr,Basis,act
from collections import deque
from time import perf_counter

def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b

def check(center_bits=1):
    n=256<<center_bits; N=2*n; start=perf_counter(); cproj=tr if center_bits==1 else lambda z:z
    def pmul(x,y):return x^y^(cproj(det(x&15,y>>4&15))<<8)
    def alpha(x):return act(x&15)|(act(x>>4&15)<<4)|(x&~255)
    def gmul(x,y):return pmul(x&(n-1),alpha(y&(n-1)) if x&n else y&(n-1))|((x^y)&n)
    gens=[4,8,64,128,n]; d=len(gens)
    nxt=[[gmul(x,g) for g in gens] for x in range(N)]
    words=[None]*N; words[0]=(); paths=[0]*N; todo=deque([0])
    while todo:
        x=todo.popleft()
        for j,y in enumerate(nxt[x]):
            if words[y] is None:
                words[y]=words[x]+(j,);paths[y]=paths[x]^(1<<(d*x+j));todo.append(y)
    assert all(w is not None for w in words)
    bad=[g for g in range(n,N) if gmul(g,g)!=0];good=[g for g in range(n) if pmul(g,g)!=0]
    def loop(g,x):
        v=0; a=x
        for j in words[g]*4:
            v^=1<<(d*x+j);x=nxt[x][j]
        assert x==a
        return v
    B=Basis();rows=0
    for g in bad:
        g2=gmul(g,g)
        for x in range(n):
            if x<gmul(x,g2):
                rows+=1;B.add(loop(g,x))
    print('bad loops',len(B.b),'time',perf_counter()-start,flush=True)
    def full(v):
        r=0
        while v:
            i=v.bit_length()-1
            if i in B.b:v^=B.b[i]
            else:r^=1<<i;v^=1<<i
        return r
    C=Basis()
    for x in range(N):
        for j,y in enumerate(nxt[x]):C.add(full(paths[x]^paths[y]^(1<<(d*x+j))))
    cb=list(C.b.values()); idx={v.bit_length()-1:i for i,v in enumerate(cb)};k=len(cb)
    assert k+len(B.b)==1+(d-1)*N
    def coord(v):
        v=full(v);r=0
        while v:
            i=v.bit_length()-1;j=idx[i];r^=1<<j;v^=cb[j]
        return r
    def translate(v,g):
        r=0
        for e in bits(v):x,j=divmod(e,d);r^=1<<(d*gmul(g,x)+j)
        return r
    mats=[[coord(translate(v,g)) for v in cb] for g in gens]
    def lin(M,v):
        r=0
        for i in bits(v):r^=M[i]
        return r
    def action(g,v):
        for j in reversed(words[g]):v=lin(mats[j],v)
        return v
    # Conjugacy classes under L; gens involutions.
    left=set(bad);reps=[]
    while left:
        g=min(left);reps.append(g);left.remove(g);todo=deque([g])
        while todo:
            x=todo.popleft()
            for z in gens:
                y=gmul(z,gmul(x,z))
                if y in left:left.remove(y);todo.append(y)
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
    survivors=[g for g in good if D.reduce(coord(loop(g,0)))]
    print('norm rank',len(D.b),'remaining dim',k-len(D.b),'good survivors',len(survivors),'time',perf_counter()-start,flush=True)
    if center_bits==1:
        assert (len(B.b),k,len(reps),len(D.b),len(survivors))==(3900,197,15,2,240)
    return survivors

if __name__=='__main__':check()
