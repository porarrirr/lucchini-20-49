"""Check the finite quotient data for the SL2(4) universal-extension route.
Python stdlib only; no enumeration of extensions or GAP library claims.
"""
from collections import Counter
from itertools import product
import sys

F = range(4)

def mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7  # X^2 + X + 1
    return out

def dot(a, b, c, d):
    return mul(a, b) ^ mul(c, d)

def mm(g, h):
    a,b,c,d = g
    e,f,i,j = h
    return (dot(a,e,b,i), dot(a,f,b,j), dot(c,e,d,i), dot(c,f,d,j))

def mv(h, v):
    a,b,c,d=h
    x,y=v
    return (dot(a,x,b,y), dot(c,x,d,y))

def add(v,w):
    return tuple(a^b for a,b in zip(v,w))

def delta(h):
    a,b,c,d=h
    u,v=mul(b,a),mul(d,c)
    return (mul(u,u),mul(v,v))

I=(1,0,0,1)
V=list(product(F,repeat=2))
H=[h for h in product(F,repeat=4) if dot(h[0],h[3],h[1],h[2])==1]

def order(h):
    g=I
    for i in range(1,61):
        g=mm(g,h)
        if g==I:
            return i
    raise AssertionError(h)

orders={h:order(h) for h in H}
assert Counter(orders.values())=={1:1,2:15,3:20,5:24}
assert all(delta(mm(g,h))==add(delta(g),mv(g,delta(h))) for g in H for h in H)
assert all(any(delta(h)!=add(mv(h,v),v) for h in H) for v in V)
h3=(0,1,1,1)
h5=next(h for h in H if orders[h]==5)
seen={I}
queue=[I]
for g in queue:
    for h in [h3,h5]:
        gh=mm(g,h)
        if gh not in seen:
            seen.add(gh); queue.append(gh)
assert len(seen)==60
counts=Counter()
for h in H:
    if orders[h] not in (1,2):
        continue
    for v,w in product(V,repeat=2):
        det=dot(v[0],w[1],v[1],w[0])
        good=(h==I and det!=0)
        if good:
            counts['good order 2']+=1
        elif h==I:
            counts['forbidden base']+=1
        elif mv(h,v)==v and mv(h,w)==w:
            counts['forbidden outside base order 2']+=1
        else:
            counts['forbidden outside base order 4']+=1
        if not good:
            # A nonzero F4-linear combination lies in (h-1)V.
            image={add(mv(h,u),u) for u in V}
            assert any((a,b)!=(0,0) and tuple(mul(a,i)^mul(b,j) for i,j in zip(v,w)) in image for a,b in product(F,repeat=2))
assert counts=={'good order 2':180,'forbidden base':76,'forbidden outside base order 2':240,'forbidden outside base order 4':3600}
print(sys.version.split()[0], 'H orders', dict(sorted(Counter(orders.values()).items())))
print('h3',h3,'h5',h5,'generated H',len(seen))
print('cocycle identities',len(H)**2,'nonprincipal against all',len(V),'coboundaries')
print(dict(counts),'total Q order',len(H)*len(V)**2)
