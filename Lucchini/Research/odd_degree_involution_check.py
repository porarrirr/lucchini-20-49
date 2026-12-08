"""Exact elementary checks for the involution-augmentation argument.
No external packages; not a search of all finite-group extensions.
"""
from itertools import product


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    return len(pivots)


def quadratic_row(v, f):
    bits = [(v >> i) & 1 for i in range(f)]
    features = bits + [bits[i] * bits[j] for i in range(f) for j in range(i+1, f)]
    return sum(x << i for i, x in enumerate(features))


for f in range(1, 9):
    n = f * (f + 1) // 2
    nullity = n - rank(quadratic_row(v, f) ^ quadratic_row(1, f) for v in range(1, 1 << f))
    assert nullity == (1 if f <= 2 else 0)
    print(f"constant-on-nonzero quadratic forms f={f}: nullity {nullity}")

# The standard involution on each Frobenius twist sends e0 to e0
# and e1 to e0+e1. On a tensor basis indexed by subsets, its column
# consists of all submasks. Check rank(b-1) = half the dimension.
for s in range(1, 9):
    cols = []
    for mask in range(1 << s):
        row, sub = 0, mask
        while True:
            row ^= 1 << sub
            if sub == 0:
                break
            sub = (sub - 1) & mask
        cols.append(row ^ (1 << mask))
    assert rank(cols) == 1 << (s - 1)
    print(f"tensor factors {s}: rank {rank(cols)} / {1 << s}")

# Over F2 an irreducible corresponds to a Frobenius orbit of subsets.
# This independently checks the combinatorial lower bound, not Steinberg's theorem.
for f in range(3, 13):
    full = (1 << f) - 1
    dims = []
    for mask in range(1, full + 1):
        shifted = ((mask << 1) & full) | (mask >> (f - 1))
        d = 1
        while shifted != mask:
            shifted = ((shifted << 1) & full) | (shifted >> (f - 1))
            d += 1
        dims.append(d * (1 << mask.bit_count()))
    assert min(dims) == 2 * f
    print(f"subset-orbit dimensions f={f}: minimum {min(dims)}")

# Negative control: induce C4 -> C2 from a subgroup C2 of SL2(8).
# The pullback of the wreath epimorphism has kernel C2^[H:C2].
# Every involution fixes a coset with nonidentity C2 label, hence every
# lift squares nontrivially there. This does not satisfy the crown condition.
def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 0b1011  # x^3+x+1
    return r


def matmul(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return (mul(a,e)^mul(b,g), mul(a,f)^mul(b,h),
            mul(c,e)^mul(d,g), mul(c,f)^mul(d,h))


I = (1,0,0,1)
t = (1,1,0,1)
H = {x for x in product(range(8), repeat=4) if mul(x[0],x[3])^mul(x[1],x[2]) == 1}
assert len(H) == 504
remaining, reps = set(H), []
while remaining:
    r = min(remaining)
    reps.append(r)
    remaining.difference_update((r, matmul(r,t)))
assert len(reps) == 252
involutions = [h for h in H if h != I and matmul(h,h) == I]
assert len(involutions) == 63
for h in involutions:
    # h*r=r*t means fixed coset rC with nontrivial label t.
    assert sum(matmul(h,r) == matmul(r,t) for r in reps) == 4
    # No other fixed coset is possible by cancellation.
    assert not any(matmul(h,r) == r for r in reps)
print("SL2(8) induced negative control: 63 involutions, 252 cosets, 4 nontrivial fixed labels each")
