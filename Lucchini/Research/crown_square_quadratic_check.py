#!/usr/bin/env python3
"""Independent small checks for the square-envelope and mixed-defect formulas."""
from itertools import product
from math import comb


def index(d, i, j):
    assert 0 <= i < j < d
    return d + i * (2*d-i-1)//2 + j-i-1


def correction(d, v, w):
    out = v & w
    for i in range(d):
        for j in range(i+1, d):
            if (v >> j & 1) and (w >> i & 1):
                out ^= 1 << index(d, i, j)
    return out


def gamma(d, v):
    return correction(d, v, v)


def polar(d, v, w):
    return gamma(d, v ^ w) ^ gamma(d, v) ^ gamma(d, w)


def multiply(d, a, b):
    v,z = a
    w,t = b
    return v^w, z^t^correction(d,v,w)


def span(rows):
    p = {}
    for r in rows:
        while r:
            i = r.bit_length()-1
            if i in p:
                r ^= p[i]
            else:
                p[i] = r
                break
    return frozenset(p.values())


def reduce(r, basis):
    for p in sorted(basis, reverse=True):
        if r >> (p.bit_length()-1) & 1:
            r ^= p
    return r


def equal_span(a, b):
    a,b = span(a),span(b)
    return all(not reduce(x,b) for x in a) and all(not reduce(x,a) for x in b)


def affine_tests(d):
    subspaces = {frozenset({0}): ()}
    frontier = [frozenset({0})]
    for s in frontier:
        for x in range(1,1<<d):
            if x in s:
                continue
            t = s | frozenset(v^x for v in s)
            if t not in subspaces:
                subspaces[t] = subspaces[s]+(x,)
                frontier.append(t)
    count = 0
    for s,b in subspaces.items():
        seen=set()
        for a in range(1<<d):
            if a in seen:
                continue
            coset={a^v for v in s}
            seen.update(coset)
            rows=[gamma(d,a)]
            rows += [gamma(d,a^u)^gamma(d,a) for u in b]
            rows += [polar(d,u,v) for i,u in enumerate(b) for v in b[i+1:]]
            assert equal_span(rows,[gamma(d,v) for v in coset])
            count += 1
    return len(subspaces),count


def main():
    d=4
    for a,b,c in product(range(1<<d),repeat=3):
        x,y,z=(a,0),(b,0),(c,0)
        assert multiply(d,multiply(d,x,y),z)==multiply(d,x,multiply(d,y,z))
    for v in range(1<<d):
        assert multiply(d,(v,0),(v,gamma(d,v)))==(0,0)
        assert multiply(d,(v,0),(v,0))==(0,gamma(d,v))
    assert affine_tests(d)==(67,307)
    # In characteristic two, N=q+1 and N^3=0 for every forbidden order-four action.
    # Check the expansion of sum_{i<j} q^i(v) wedge q^j(u).
    co={(a,b):sum(comb(i,a)*comb(j,b) for i in range(4) for j in range(i+1,4))%2
        for a,b in product(range(3),repeat=2)}
    assert {x for x,c in co.items() if c}=={(0,2),(1,1),(2,0),(2,1),(2,2)}
    # IA automorphisms of the rank-two free class-two exponent-four group.
    d=2
    elems=list(product(range(4),range(8)))
    count=0
    for c1,c2 in product(range(8),repeat=2):
        def f(a):
            v,z=a
            return v,z^(c1 if v&1 else 0)^(c2 if v&2 else 0)
        for a,b in product(elems,repeat=2):
            assert f(f(a))==a
            assert f(multiply(d,a,b))==multiply(d,f(a),f(b))
        count+=1
    print('PASS: 4096 associativity triples, 307 affine spaces, mixed expansion,',count,'IA automorphisms')

if __name__=='__main__':
    main()
