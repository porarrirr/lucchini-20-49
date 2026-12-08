"""Exact finite sanity checks for the semisimple lifting reduction.

No GAP enumeration or claim of checking arbitrary groups. Python standard library.
"""
from itertools import permutations, product
from math import lcm


def closure(identity, mul, generators):
    seen = {identity}
    todo = [identity]
    for x in todo:
        for y in generators:
            z = mul(x, y)
            if z not in seen:
                seen.add(z)
                todo.append(z)
    return seen


def parity(p):
    return sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p))) % 2


P = list(permutations(range(5)))
idx = {p: i for i, p in enumerate(P)}
one = idx[tuple(range(5))]
sign = [parity(p) for p in P]
T = [[idx[tuple(p[q[i]] for i in range(5))] for q in P] for p in P]
A = [i for i in range(len(P)) if sign[i] == 0]


def order(i):
    x, n = i, 1
    while x != one:
        x, n = T[x][i], n + 1
    return n


orders = [order(i) for i in range(len(P))]


def exp(elements, ord_fn):
    return lcm(*(ord_fn(x) for x in elements))


def sign_pair(s, t):
    size = 120 if s or t else 60
    for a, b in product(range(120), repeat=2):
        if sign[a] == s and sign[b] == t:
            if len(closure(one, lambda x, y: T[x][y], (a, b))) == size:
                return a, b
    raise AssertionError((s, t))


pairs = {(s, t): sign_pair(s, t) for s, t in product(range(2), repeat=2)}


def xor(x, y):
    return tuple(a ^ b for a, b in zip(x, y))


def test_product(second_is_c2):
    # G=S5 x C2 or S5 x S5. N=A5 x 1 or A5 x A5.
    second = range(2) if second_is_c2 else range(120)
    identity = (one, 0 if second_is_c2 else one)
    def mul(x, y):
        return T[x[0]][y[0]], x[1] ^ y[1] if second_is_c2 else T[x[1]][y[1]]
    def image(x):
        return sign[x[0]], x[1] if second_is_c2 else sign[x[1]]
    def ord_fn(x):
        return lcm(orders[x[0]], (1 if x[1] == 0 else 2) if second_is_c2 else orders[x[1]])
    points = list(product(range(120), second))
    Q = list(product(range(2), repeat=2))
    for u, v in product(Q, repeat=2):
        B = closure((0, 0), xor, (u, v))
        a, b = pairs[u[0], v[0]]
        c, d = (u[1], v[1]) if second_is_c2 else pairs[u[1], v[1]]
        H = closure(identity, mul, ((a, c), (b, d)))
        F = [x for x in points if image(x) in B]
        assert {image(x) for x in H} == B
        assert H.issubset(F)
        assert exp(H, ord_fn) == exp(F, ord_fn)
    if second_is_c2:
        # Equal exponents in Q do not imply equal exponents of preimages.
        B = {(0, 0), (0, 1)}
        assert exp(points, ord_fn) == 60
        assert exp((x for x in points if image(x) in B), ord_fn) == 30
    print(f"S5 x {'C2' if second_is_c2 else 'S5'}: all 16 quotient pairs PASS")


def test_wreath():
    # G=A5 wr C2, N=A5^2, two simple factors in a single orbit.
    def mul(x, y):
        a, b, s = x
        c, d, t = y
        if s:
            c, d = d, c
        return T[a][c], T[b][d], s ^ t
    def ord_fn(x):
        a, b, s = x
        return 2 * orders[T[a][b]] if s else lcm(orders[a], orders[b])
    a, b = pairs[0, 0]
    x, y = (a, one, 1), (b, one, 0)
    identity = (one, one, 0)
    choices = {(0, 0): ((a, a, 0), (b, b, 0)), (1, 0): (x, y),
               (0, 1): (y, x), (1, 1): (x, mul(x, y))}
    points = list(product(A, A, range(2)))
    for (u, v), gens in choices.items():
        assert tuple(g[2] for g in gens) == (u, v)
        H = closure(identity, mul, gens)
        F = [z for z in points if z[2] == 0 or u or v]
        assert H.issubset(F)
        assert exp(H, ord_fn) == exp(F, ord_fn)
    assert exp(points, ord_fn) == 60
    print("A5 wr C2: all 4 quotient pairs PASS")


def test_abelian_hall_layers():
    # G=A4 x C5^2, A=V4 x C5^2, Q=C3. Two missing primes.
    A4 = [i for i in A if P[i][4] == 4]
    V4 = [i for i in A4 if orders[i] <= 2]
    h = next(i for i in A4 if orders[i] == 3)
    quotient = {T[z][v]: j for j, z in enumerate((one, h, T[h][h])) for v in V4}
    assert len(quotient) == 12
    points = list(product(A4, range(5), range(5)))
    def mul(x, y):
        return T[x[0]][y[0]], (x[1] + y[1]) % 5, (x[2] + y[2]) % 5
    def ord_fn(x):
        return lcm(orders[x[0]], 5 if x[1] or x[2] else 1)
    for u, v in product(range(3), repeat=2):
        if u or v:
            a, b = next((a, b) for a, b in product(A4, repeat=2)
                        if quotient[a] == u and quotient[b] == v
                        and len(closure(one, lambda x, y: T[x][y], (a, b))) == 12)
        else:
            a, b = next(z for z in V4 if z != one), one
        H = closure((one, 0, 0), mul, ((a, 1, 0), (b, 0, 0)))
        F = [z for z in points if u or v or quotient[z[0]] == 0]
        assert {quotient[z[0]] for z in H} == ({0, 1, 2} if u or v else {0})
        assert H.issubset(F)
        assert exp(H, ord_fn) == exp(F, ord_fn) == (30 if u or v else 10)
    print("A4 x C5^2: all 9 quotient pairs PASS")


if __name__ == "__main__":
    test_product(True)
    test_product(False)
    test_wreath()
    test_abelian_hall_layers()
    print("Equal-quotient-exponent / unequal-preimage-exponent example PASS")
