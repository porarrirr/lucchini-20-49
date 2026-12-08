"""Exact rank-two free class-two exponent-4n regression, no GAP required."""
from itertools import product
from math import gcd
from random import Random


def mul(g, h, m, cmod):
    a, b, c = g
    d, e, f = h
    return ((a+d) % m, (b+e) % m, (c+f+b*d) % cmod)

def power(g, n, m, cmod):
    a, b, c = g
    return (n*a % m, n*b % m, (n*c+n*(n-1)//2*b*a) % cmod)

def member(S, t, n):
    m = 4*n
    # In the free class-two exponent-m group, [y,x] has order m/2.
    # Mod out the central commutators of s^n with x and y first.
    cmod = m//2
    for a, b, _ in S:
        cmod = gcd(cmod, n*a, n*b)
    # Images of s^n are now central and have order dividing four.
    H = {(0, 0, 0)}
    for s in S:
        factors = [power(s, n*i, m, cmod) for i in range(4)]
        H = {mul(h, f, m, cmod) for h in H for f in factors}
    return power(t, n, m, cmod) in H

def direct_member(S, t, n):
    m = 4*n
    cmod = m//2
    generators = [power(s, n, m, cmod) for s in S]
    for a, b, _ in generators.copy():
        generators.extend([(0, 0, a % cmod), (0, 0, b % cmod)])
    seen = {(0, 0, 0)}
    queue = [(0, 0, 0)]
    for g in queue:
        for h in generators:
            p = mul(g, h, m, cmod)
            if p not in seen:
                seen.add(p)
                queue.append(p)
    return power(t, n, m, cmod) in seen

def main():
    rng = Random(2049)
    x, y, xy = (1, 0, 0), (0, 1, 0), (1, 1, 0)
    assert member([x, y], xy, 1)
    assert not member([x, y], xy, 2)
    counts = {True: 0, False: 0}
    direct_count = 0
    for i in range(5000):
        S = [tuple(rng.randint(-8, 8) for _ in range(3))
             for _ in range(rng.randint(0, 5))]
        t = tuple(rng.randint(-8, 8) for _ in range(3))
        expected = member(S, t, 2)
        counts[expected] += 1
        for n in (4, 8, 16, 32, 64, 3*2, 5*2):
            assert member(S, t, n) == expected, (S, t, n)
        if i < 250:
            for n in (1, 2, 4):
                assert member(S, t, n) == direct_member(S, t, n)
                direct_count += 1
    print(f'5000 rank-two instances, 35000 even-n comparisons; membership {counts}')
    print(f'{direct_count} independent BFS cross-checks; n=1 vs n=2 distinction verified')


if __name__ == '__main__':
    main()
