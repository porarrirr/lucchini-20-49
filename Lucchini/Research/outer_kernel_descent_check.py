"""Exact finite examples of the outer-trivial-summand descent, not (L) obstructions."""
from collections import defaultdict
from itertools import product


def d8_mul(x, y):
    r, s = x % 4, x // 4
    u, v = y % 4, y // 4
    return (r + (-1 if s else 1) * u) % 4 + 4 * (s ^ v)


def order(x, mul, one):
    y, n = x, 1
    while y != one:
        y = mul(y, x)
        n += 1
    return n


def power(x, n, mul, one):
    y = one
    for _ in range(n):
        y = mul(y, x)
    return y


def is_p_power(n, p):
    while n % p == 0:
        n //= p
    return n == 1


def check(p, n, factors, odd, bmod, swap):
    zero = (0,) * factors
    one = (0, zero, 0, 0)

    def mul(x, y):
        r, ds, j, b = x
        s, es, k, e = y
        if b % 2:
            s = -s
            if swap:
                es = es[::-1]
        return ((r+s) % n, tuple(d8_mul(d, t) for d, t in zip(ds, es)),
                (j+k) % odd, (b+e) % bmod)

    def pi(x):
        return x[0] % p, x[3] % 2

    elements = [(r, ds, j, b) for r, ds, j, b in product(
        range(n), product(range(8), repeat=factors), range(odd), range(bmod))]
    kernel = [x for x in elements if pi(x) == (0, 0)]
    gens = [(p % n, zero, 0, 0), (0, zero, 1 % odd, 0),
            (0, zero, 0, 2 % bmod)]
    for i in range(factors):
        for g in (1, 4):
            ds = list(zero)
            ds[i] = g
            gens.append((0, tuple(ds), 0, 0))
    p_orders = {x: o for x in elements if is_p_power(o := order(x, mul, one), p)}
    C = [x for x in p_orders if pi(x)[1] == 0
         and all(mul(x, k) == mul(k, x) for k in gens)]
    Cset = set(C)
    assert {pi(x) for x in C} == {(r, 0) for r in range(p)}
    assert all(mul(x, k) == mul(k, x) for x in C for k in kernel)
    assert all(mul(x, y) in Cset for x in C for y in C)
    max_p = max(p_orders.values())
    m = max_p // p
    assert max(o for x, o in p_orders.items() if pi(x)[0] == 0) <= m
    # The chosen B lift has order bmod. It need not split (bmod=4).
    t = (0, zero, 0, 1)
    ti = (0, zero, 0, bmod-1)
    def alpha(c, b):
        return mul(mul(t, c), ti) if b else c
    assert all(alpha(c, 1) in Cset and alpha(alpha(c, 1), 1) == c for c in C)
    one2 = (one, 0)
    def mul2(x, y):
        c, b = x
        d, e = y
        return mul(c, alpha(d, b)), (b+e) % 2
    left, right = defaultdict(set), defaultdict(set)
    for x in p_orders:
        v = power(x, m, mul, one)
        assert v in Cset
        left[pi(x)].add(v)
    orders2 = []
    for c, b in product(C, range(2)):
        x = (c, b)
        o = order(x, mul2, one2)
        if is_p_power(o, p):
            orders2.append(o)
            v, e = power(x, m, mul2, one2)
            assert e == 0
            right[(pi(c)[0], b)].add(v)
    assert left == right
    assert max(orders2) == max_p
    # Cardinality of the new kernel agrees with the p-part of Z(K).
    assert len(C) == p * sum(pi(c) == (0, 0) for c in C)
    print(f'p={p}: |G|={len(elements)}, |K|={len(kernel)}, |Gprime|={2*len(C)}, '
          f'p-elements={len(p_orders)}/{len(orders2)}, E_p={max_p}, '
          f'{len(left)} fibers, {sum(map(len,left.values()))} distinct fiber-power pairs')


if __name__ == '__main__':
    check(2, 16, 2, 3, 4, True)
    check(3, 9, 1, 1, 2, False)
