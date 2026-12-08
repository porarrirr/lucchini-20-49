#!/usr/bin/env python3
"""Exact determinant square-form and standard E checks (not an extension search)."""
from itertools import product
def mul(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return r
def tr(a):return a^mul(a,a)
def smul(a,u):return (mul(a,u[0]),mul(a,u[1]))
def det(u,v):return mul(u[0],v[1])^mul(u[1],v[0])
def bits(u):return u[0]|(u[1]<<2)
def tensor(u,v):
    return sum(1<<(4*i+j) for i in range(4) for j in range(4)
               if (bits(u)>>i)&1 and (bits(v)>>j)&1)
V=list(product(range(4),repeat=2))
rows={tensor(u,smul(a,u)) for u in V for a in range(4)}
def rank(rows):
    basis={}
    for r in rows:
        while r:
            i=r.bit_length()-1
            if i in basis:r^=basis[i]
            else:basis[i]=r;break
    return len(basis)
assert rank(rows)==14
basis_vectors=[(1,0),(2,0),(0,1),(0,2)]
expected={sum(tr(mul(a,det(u,v)))<<(4*i+j)
              for i,u in enumerate(basis_vectors)
              for j,v in enumerate(basis_vectors)) for a in range(4)}
actual={m for m in range(65536)
        if all((m&r).bit_count()%2==0 for r in rows)}
assert actual==expected and len(actual)==4
for a in (1,2,3):
    assert all(any(tr(mul(a,det(u,v))) for v in V)
               for u in V if u!=(0,0))
def act(h,u):
    a,b,c,d=h
    return (mul(a,u[0])^mul(b,u[1]),mul(c,u[0])^mul(d,u[1]))
I=(1,0,0,1)
H=[h for h in product(range(4),repeat=4)
   if mul(h[0],h[3])^mul(h[1],h[2])==1]
inv=[h for h in H if all(act(h,act(h,u))==u for u in V)]
assert len(H)==60 and len(inv)==16
good=bad4=bad2=0
for h,u,v,c in product(inv,V,V,range(2)):
    hu,hv=act(h,u),act(h,v)
    uu=tuple(a^b for a,b in zip(u,hu))
    vv=tuple(a^b for a,b in zip(v,hv))
    cc=tr(det(u,hv))
    assert tr(det(uu,vv))==0
    order4=bool(uu!=(0,0) or vv!=(0,0) or cc)
    if h==I:
        assert order4==bool(tr(det(u,v)))
        good+=order4
    elif order4:bad4+=1
    if h!=I and uu==vv==(0,0):
        assert cc==0
        bad2+=1
assert (good,bad4,bad2)==(240,7200,480)
print("rank",rank(rows),"forms",len(actual),"nondegenerate nonzero forms",3)
print("H",len(H),"2-elements H",len(inv),"E 2-elements",len(inv)*len(V)**2*2)
print("good order4",good,"bad order4",bad4,"outside-base order<=2",bad2)
