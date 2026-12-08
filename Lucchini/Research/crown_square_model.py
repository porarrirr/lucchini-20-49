"""Exact GF(4) tensor-algebra model; no external libraries."""
from itertools import product

# GF(4) = GF(2)[t]/(t^2+t+1). A,B are first column; C,D second.
def mul4(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return out

TOP = (4,)
PAIRS = {(0, 3), (1, 2)}

def mult(x, y):
    out = {}
    for i, a in x.items():
        for j, b in y.items():
            if i == TOP or j == TOP:
                continue
            w = i + j
            if len(w) > 4:
                continue
            if len(w) == 4:
                if w[:2] not in PAIRS or w[2:] not in PAIRS:
                    continue
                w = TOP
            out[w] = out.get(w, 0) ^ mul4(a, b)
    return {w: a for w, a in out.items() if a}

def add(*xs):
    out = {}
    for x in xs:
        for w, a in x.items():
            out[w] = out.get(w, 0) ^ a
    return {w: a for w, a in out.items() if a}

def sq(x):
    return mult(x, x)

def four(x):
    return sq(sq(x))

counts = [0, 0]
for a, b, c, d in product(range(4), repeat=4):
    w = { (i,): z for i, z in enumerate((a,b,c,d)) if z }
    det = mul4(a, d) ^ mul4(b, c)
    expected = mul4(det, det)
    assert four(w) == ({TOP: expected} if expected else {})
    counts[bool(det)] += 1
assert counts == [76, 180]

# K=1+J^2 is abelian, with exponent 4. Degree-2 products commute.
for i, j in product(product(range(4), repeat=2), repeat=2):
    assert mult({i: 1}, {j: 1}) == mult({j: 1}, {i: 1})
assert sq({(0,3): 1}) == {TOP: 1}
# The upper exponent layer lies in the commutator space [W,K[2]].
for z in range(1,4):
    u, v = {(0,): 1}, {(3,0,3): z}
    assert add(mult(u,v), mult(v,u)) == {TOP: z}

# h: e1 -> e1, e2 -> e1+e2. In (1+u,h)^2 = 1+v,
# take u=B, h(u)=A+B. v has rank-one degree-one component A.
u, hu = {(1,): 1}, {(0,): 1, (1,): 1}
v = add(u, hu, mult(u, hu))
assert sq(v) and not four(v)
print('GF(4) rank-deficient/full-rank vectors:', counts)
print('All 256 degree-2 basis product commutations checked.')
print('Top layer nontrivial commutators checked for all nonzero GF(4) scalars.')
print('One-coordinate transvection lift has order 8; not a counterexample.')
