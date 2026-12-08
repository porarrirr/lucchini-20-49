"""Exact finite sanity checks for class-two selective exponent compression.

Not a GAP group-library search and not a proof of Kourovka 20.49.
The accompanying note proves the compression and sharpness independently.
"""
from itertools import product
from random import Random


def cyclic_heisenberg(p, b, a, k):
    """C_(p^a) x UT_3(Z/p^k), with quotient C_(p^b).

    BAD = quotient residues divisible by p. Enumerate the whole group
    and check all steps to a=b+2 (p=2) or a=b+1 (odd p).
    """
    L, q = p**a, p**k
    one = (0, 0, 0, 0)

    def mul(x, y):
        t, u, v, w = x
        s, U, V, W = y
        return ((t+s) % L, (u+U) % q, (v+V) % q, (w+W+u*V) % q)

    def power(x, n):
        t, u, v, w = x
        return (n*t % L, n*u % q, n*v % q,
                (n*w+n*(n-1)//2*u*v) % q)

    def subgroup(gens):
        gens = tuple(gens)
        seen, todo = {one}, [one]
        while todo:
            x = todo.pop()
            for y in gens:
                z = mul(x, y)
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
        return seen

    elements = list(product(range(L), range(q), range(q), range(q)))
    bad = [x for x in elements if x[0] % p == 0]
    kernel = [x for x in elements if x[0] % p**b == 0]
    assert mul((0, 1, 0, 0), (0, 0, 1, 0)) != mul((0, 0, 1, 0), (0, 1, 0, 0))
    N = {one}
    x = (1, 0, 0, 0)
    sizes = []
    final = b + (2 if p == 2 else 1)
    for j in range(a, final, -1):
        assert all(power(y, p**j) in N for y in elements)
        assert all(power(y, p**(j-1)) in N for y in bad)
        assert power(x, p**(j-1)) not in N
        S = {power(y, p**(j-2)) for y in bad}
        S.update(power(y, p**(j-1)) for y in elements)
        assert all(power(y, p) in N for y in S)
        if j >= b+3:
            assert all(mul(mul(u, v), power(mul(v, u), L-1)) in N
                       for u in S for v in S)
        N2 = subgroup(S | N)
        assert all(power(y, p) in N for y in N2)
        assert all(y in kernel for y in N2)
        # Verify normality in the original group using its four generators.
        gs = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
        for g in gs:
            assert all(mul(mul(g, y), power(g, L-1)) in N2 for y in N2)
        assert all(power(y, p**(j-1)) in N2 for y in elements)
        assert all(power(y, p**(j-2)) in N2 for y in bad)
        assert power(x, p**(j-2)) not in N2
        sizes.append(len(N2))
        N = N2
    print(f"cyclic-Heisenberg p={p} b={b} a={a} k={k}: "
          f"{len(elements)} elements, normal subgroup sizes {sizes}, final a={final}")


def ut_boundary(b):
    """UT_(2^(b+1)+1)(F2), kernel 1+J^(2^b), selective maximum.

    All matrices enumerated for b=1; for b>1 check 1024 seeded samples
    and all explicit kernel-transvection certificates (not all matrices).
    """
    m = 2**b
    n = 2*m+1
    zero = (0,)*n
    positions = [(i,j) for i in range(n) for j in range(i+1,n)]

    def matrix(edges):
        rows = [0]*n
        for i,j in edges:
            rows[i] ^= 1<<j
        return tuple(rows)

    def prod(A, B):
        rows = []
        for row in A:
            v = 0
            while row:
                bit = row & -row
                v ^= B[bit.bit_length()-1]
                row ^= bit
            rows.append(v)
        return tuple(rows)

    def mul(A, B):
        return tuple(a^b^c for a,b,c in zip(A,B,prod(A,B)))

    def power2(A, e):
        for _ in range(e):
            A = prod(A,A)
        return A

    def good(A):
        return all(A[i] & (1<<(i+1)) for i in range(n-1))

    def quotient(A):
        return tuple(row & ((1<<min(n,i+m))-1) for i,row in enumerate(A))

    top = matrix([(0,n-1)])
    x = matrix([(i,i+1) for i in range(n-1)])
    assert power2(x,b+1) == top and power2(x,b+2) == zero
    assert quotient(power2(x,b-1)) != zero
    y = matrix([(i,i+1) for i in range(m)])
    z = matrix([(i,i+1) for i in range(m,2*m)])
    Y,Z = power2(y,b),power2(z,b)
    assert not good(y) and not good(z)
    assert power2(Y,1) == power2(Z,1) == zero
    assert mul(Y,Z) != mul(Z,Y)
    assert prod(Y,Z) == top and prod(Z,Y) == zero
    count = 0
    for i,j in positions:
        if j-i < m:
            continue
        path = [i+t for t in range(m)] + [j]
        root = matrix(zip(path,path[1:]))
        assert not good(root)
        assert power2(root,b) == matrix([(i,j)])
        assert quotient(power2(root,b)) == zero
        count += 1
    # Every 1+E_ij with j-i>=m has thus been certified as a BAD m-th power.
    rng = Random(2049+b)
    if b == 1:
        samples = (matrix(e for k,e in enumerate(positions) if mask>>k&1)
                   for mask in range(1<<len(positions)))
    else:
        samples = (matrix(e for e in positions if rng.getrandbits(1))
                   for _ in range(1024))
    tested, goods = 0,0
    for A in samples:
        assert power2(A,b+1) == (top if good(A) else zero)
        assert power2(A,b+2) == zero
        assert quotient(power2(A,b)) == zero
        tested += 1
        goods += good(A)
    print(f"UT boundary b={b}: n={n}, {tested} matrices "
          f"({'exhaustive' if b==1 else 'seeded sample'}), {goods} good, "
          f"{count} kernel generators certified; BAD top powers do not commute")


if __name__ == '__main__':
    for case in [(2,1,5,2),(2,2,6,2),(3,1,5,1),(3,2,5,1)]:
        cyclic_heisenberg(*case)
    for b in (1,2,3):
        ut_boundary(b)
