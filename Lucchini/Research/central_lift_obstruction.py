"""Exhaustive fixed-pair lifting check for C4 x C2 x C2 -> C2^3."""
from itertools import product
from math import lcm


def elements(moduli):
    return tuple(product(*(range(m) for m in moduli)))


def exponent(a, b, moduli):
    # In an abelian group, exp(<a,b>) = lcm(ord(a), ord(b)).
    def order(x):
        from math import gcd
        return lcm(*(m // gcd(m, t) for m, t in zip(moduli, x)))
    return lcm(order(a), order(b))


def projection(x):
    return (x[0] % 2, x[1], x[2])


def main():
    g, q = (4, 2, 2), (2, 2, 2)
    G, Q = elements(g), elements(q)
    zero = (0, 0, 0)
    lifts = {x: tuple(y for y in G if projection(y) == x) for x in Q}
    eligible = bad = independent = bad_independent = checked = 0
    for a, b in product(Q, repeat=2):
        if exponent(a, b, q) != lcm(*q):
            continue
        eligible += 1
        pair_lifts = tuple(product(lifts[a], lifts[b]))
        checked += len(pair_lifts)
        successes = [exponent(x, y, g) == lcm(*g) for x, y in pair_lifts]
        # In fact success is independent of the lift for this extension.
        assert all(s == bool(a[0] or b[0]) for s in successes)
        independent_pair = a != zero and b != zero and a != b
        independent += independent_pair
        bad += not any(successes)
        bad_independent += independent_pair and not any(successes)
    assert (eligible, bad, independent, bad_independent, checked) == (63, 15, 42, 6, 252)
    a, b = (0, 1, 0), (0, 0, 1)
    assert all(exponent(x, y, g) == 2 for x, y in product(lifts[a], lifts[b]))
    print(f"eligible={eligible}, no_lift={bad}, independent={independent}, "
          f"independent_no_lift={bad_independent}, lift_pairs={checked}")


if __name__ == "__main__":
    main()
