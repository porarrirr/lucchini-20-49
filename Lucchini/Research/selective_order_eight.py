"""Exact F_2 group-algebra calculation; see research/failures/selective-order-eight-module.md."""
from itertools import product
from time import perf_counter

# F4 = F2[t]/(t^2+t+1); v = x+4*y in F4^2.
def mul(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return r

def det(u,v):return mul(u&3,v>>2)^mul(u>>2,v&3)
def tr(x):return x^mul(x,x)
H=[(a,b,c,d) for a,b,c,d in product(range(4),repeat=4) if mul(a,d)^mul(b,c)==1]
assert len(H)==60
# Fix a single involution h=(1 1; 0 1).
def act(u):return ((u&3)^(u>>2))|((u>>2)<<2)
assert all(act(act(u))==u for u in range(16))

class Basis:
    def __init__(self):self.b={}
    def reduce(self,v):
        while v:
            p=v.bit_length()-1
            if p not in self.b:return v
            v^=self.b[p]
        return 0
    def add(self,v):
        v=self.reduce(v)
        if v:self.b[v.bit_length()-1]=v;return True
        return False

def check(center_bits):
    start=perf_counter()
    n=256<<center_bits
    cproj=tr if center_bits==1 else lambda z:z
    def pmul(x,y):return x^y^(cproj(det(x&15,y>>4&15))<<8)
    def alpha(x):return act(x&15)|(act(x>>4&15)<<4)|(x&~255)
    def gmul(x,y):
        return pmul(x&(n-1),alpha(y&(n-1)) if x&n else y&(n-1))|((x^y)&n)
    for x in range(n):
        for y in range(n):assert alpha(pmul(x,y))==pmul(alpha(x),alpha(y))
    bad=[w|n for w in range(n) if gmul(w|n,w|n)!=0]
    good=[w for w in range(n) if pmul(w,w)!=0]
    assert all(gmul(gmul(g,g),gmul(g,g))==0 for g in bad)
    assert all(det(g&15,g>>4&15)!=0 for g in good)
    B=Basis(); rows=0
    for g in bad:
        for x in range(n):
            y=gmul(g,x);z=gmul(g,y);t=gmul(g,z)
            if x<z:
                rows+=1
                B.add((1<<x)^(1<<y)^(1<<z)^(1<<t))
    survivors=[]
    for g in good:
        g2=gmul(g,g);g3=gmul(g,g2)
        assert gmul(g,g3)==0
        if B.reduce(1^(1<<g)^(1<<g2)^(1<<g3)):survivors.append(g)
    print(f'center_bits={center_bits} P={n} local_group={2*n} bad={len(bad)} good={len(good)} rows={rows} rank={len(B.b)} survivors={len(survivors)} seconds={perf_counter()-start:.3f}',flush=True)
    assert not survivors

if __name__=='__main__':
    check(1)
    check(2)
