"""Exact sanity checks of the Sylow-normalizer reduction (not a crown search)."""
from itertools import product


def identity(n):
    return tuple(range(n))


def mul(a, b):
    return tuple(a[i] for i in b)


def inv(a):
    return tuple(a.index(i) for i in range(len(a)))


def cycle(n, *points):
    a = list(identity(n))
    for i, j in zip(points, points[1:] + points[:1]):
        a[i] = j
    return tuple(a)


def group(n, *gens):
    result = {identity(n)}
    todo = list(result)
    while todo:
        a = todo.pop()
        for b in gens:
            c = mul(a, b)
            if c not in result:
                result.add(c)
                todo.append(c)
    return result


def order(a):
    e = identity(len(a))
    b = a
    k = 1
    while b != e:
        b = mul(b, a)
        k += 1
    return k


def part(n, p):
    v = 1
    while n % p == 0:
        n //= p
        v *= p
    return v


def normalizer(G, P):
    return {g for g in G if all(mul(mul(g, x), inv(g)) in P for x in P)}


def check(G, K, U, S, p):
    assert K <= U <= G and S <= G
    assert normalizer(G, K) == normalizer(G, U) == G
    assert part(len(U)//len(K), p) == len(U)//len(K)
    assert len(S) == part(len(G), p)
    P = S & U
    assert len(P) == part(len(U), p)
    N = normalizer(G, P)
    assert S <= N
    assert {mul(k, n) for k, n in product(K, N)} == G
    assert {mul(k, x) for k, x in product(K, P)} == U
    assert max(part(order(g), p) for g in G) == max(part(order(g), p) for g in N)
    J = K & N
    R = K & P
    assert normalizer(N, R) == N and len(R) == part(len(J), p)
    print(f'p={p}: |G|={len(G)}, |U|={len(U)}, |P|={len(P)}, |N|={len(N)}, |N∩K|={len(J)}')
    return P, N


def main():
    # S3 x D8: the full 2-order is attained outside U; N is proper.
    n = 7
    a, b = cycle(n, 0, 1, 2), cycle(n, 0, 1)
    r, s = cycle(n, 3, 4, 5, 6), cycle(n, 4, 6)
    G = group(n, a, b, r, s)
    K, U, S = group(n, a), group(n, a, b, mul(r, r)), group(n, b, r, s)
    P, N = check(G, K, U, S, 2)
    assert N != G and r in N - U and order(r) == 4
    # A4, p=3: reduction removes the entire p'-kernel V4.
    n = 4
    a = cycle(n, 0, 1, 2)
    b = mul(cycle(n, 0, 1), cycle(n, 2, 3))
    c = mul(cycle(n, 0, 2), cycle(n, 1, 3))
    G, K = group(n, a, b), group(n, b, c)
    P, N = check(G, K, G, group(n, a), 3)
    assert N & K == {identity(n)}
    # C2^2 x A4, p=2: normal P and C_G(P)=Z(P) do NOT force K to be a p-group.
    n = 8
    a = cycle(n, 0, 1, 2)
    b = mul(cycle(n, 0, 1), cycle(n, 2, 3))
    c = mul(cycle(n, 0, 2), cycle(n, 1, 3))
    d, e = cycle(n, 4, 5), cycle(n, 6, 7)
    G, K = group(n, a, b, d, e), group(n, a, b)
    P, N = check(G, K, G, group(n, b, c, d, e), 2)
    assert N == G and len(K) == 12 and len(P & K) == 4
    C = {g for g in G if all(mul(g, x) == mul(x, g) for x in P)}
    assert C == P  # P is abelian.
    print('All three exact checks passed; none is a local obstruction.')


if __name__ == '__main__':
    main()
