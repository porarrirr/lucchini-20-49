"""A 10-dimensional norm-only obstruction module, not a group counterexample."""
from itertools import product
import sys


def fm(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return r

I=(1,0,0,1); O=(0,0,0,0); E=(O,I)
def mm(a,b):
    x,y,z,w=a;u,v,s,t=b
    return (fm(x,u)^fm(y,s),fm(x,v)^fm(y,t),
            fm(z,u)^fm(w,s),fm(z,v)^fm(w,t))
def det(w):return fm(w[0],w[3])^fm(w[1],w[2])
def add(a,b):return tuple(x^y for x,y in zip(a,b))
def mul(a,b):return add(a[0],mm(a[1],b[0])),mm(a[1],b[1])
def unpack(v):return tuple((v>>(2*i))&3 for i in range(4))
def pack(w):return sum(x<<(2*i) for i,x in enumerate(w))
def f(w):return det(w)&1

def polar(w,u):return f(add(w,u))^f(w)^f(u)
def B(v,t):
    a=v&1;b=(v>>9)&1;u=unpack(v>>1)
    c=t&1;d=(t>>9)&1;z=unpack(t>>1)
    return (a&d)^(b&c)^polar(u,z)

def act(q,v):
    w,h=q;a=v&1;u=mm(h,unpack(v>>1));b=(v>>9)&1
    return a|(pack(add(u,w) if a else u)<<1)|((b^polar(w,u)^(a&f(w)))<<9)

def linear(v,cols):
    out=0
    while v:
        z=v&-v;v^=z;out^=cols[z.bit_length()-1]
    return out

H=[h for h in product(range(4),repeat=4) if det(h)==1]
Q=list(product(product(range(4),repeat=4),H))
basis=[1<<i for i in range(10)]
assert all(any(B(v,u) for u in basis) for v in range(1,1024))
A={q:tuple(act(q,v) for v in basis) for q in Q}
assert A[E]==tuple(basis)
gens=[(I,I),(O,(0,1,1,1)),(O,(0,1,1,2))]
seen={E};queue=[E]
for q in queue:
    for g in gens:
        qg=mul(q,g)
        assert A[qg]==tuple(linear(v,A[q]) for v in A[g])
        if qg not in seen:seen.add(qg);queue.append(qg)
assert len(seen)==15360
# Verify linear action formula on all 1024 vectors for each generator.
assert all(act(g,v)==linear(v,A[g]) for g in gens for v in range(1024))
# Generator isometries imply invariance for the whole group.
assert all(B(u,v)==B(linear(u,A[g]),linear(v,A[g])) for g in gens for u,v in product(basis,repeat=2))
nb=n2=n4=ng=nm=0
for q in Q:
    q2=mul(q,q);q3=mul(q2,q);q4=mul(q2,q2)
    if q4!=E:continue
    w,h=q
    if h==I and det(w):
        ng+=B(1,act(q,1))!=0
        assert B(1,act(q,1))==f(w)
        continue
    nb+=1
    assert all(v^a^b^c==0 for v,a,b,c in zip(basis,A[q],A[q2],A[q3]))
    if q2==E:
        n2+=1
        assert all(B(v,linear(v,A[q]))==0 for v in range(1024))
    else:
        n4+=1
        # The central-commutator mixed identity would require q^2=1 on V.
        assert A[q2]!=A[E]
        nm+=1
assert (nb,n2,n4,ng,nm)==(3916,316,3600,120,3600)
print(sys.version.split()[0], 'dimension 10; 15360 action elements;', nb,
      'bad norms;', n2*1024, 'bad involution diagonal checks;', ng,
      'good diagonal witnesses;', nm, 'bad order-four mixed failures')
