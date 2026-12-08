"""Exhaustive check of one explicit D8 x C2 quotient; no group library."""
from itertools import product
from math import lcm


def check(modulus):
    # (i,j,k) denotes r^i s^j t^k.
    one = (0, 0, 0)
    group = set(product(range(modulus), range(2), range(2)))

    def mul(x, y):
        i, j, k = x
        a, b, c = y
        return ((i + (-1)**j * a) % modulus, (j+b) % 2, (k+c) % 2)

    def order(x):
        y = one
        for n in range(1, len(group)+1):
            y = mul(y, x)
            if y == one:
                return n
        raise AssertionError("not a group element")

    def closure(a, b):
        seen = {one}
        todo = [one]
        while todo:
            x = todo.pop()
            for y in (a, b):
                z = mul(x, y)
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
        return seen

    def exp(elements):
        return lcm(*(order(x) for x in elements))

    return group, mul, order, closure, exp


def main():
    G, _, _, closure, exp = check(4)
    Q, _, _, qclosure, qexp = check(2)
    pi = lambda x: (x[0] % 2, x[1], x[2])
    a_bar, b_bar = (0, 1, 0), (0, 0, 1)
    assert len(G) == 16 and len(Q) == 8
    assert exp(G) == 4 and qexp(Q) == 2
    B = qclosure(a_bar, b_bar)
    assert len(B) == 4 and qexp(B) == 2
    preimage = {x for x in G if pi(x) in B}
    assert len(preimage) == 8 and exp(preimage) == 2
    lifts = list(product(sorted(x for x in G if pi(x) == a_bar),
                         sorted(x for x in G if pi(x) == b_bar)))
    assert len(lifts) == 4
    for a, b in lifts:
        H = closure(a, b)
        assert len(H) == 4 and exp(H) == 2
        print(f"{a}, {b}: |H|={len(H)}, exp(H)={exp(H)}")
    assert exp(closure((1, 0, 0), (0, 1, 0))) == 4
    print("PASS: all four lifts fail; original conjecture holds for G")


if __name__ == "__main__":
    main()
