"""Exact exhaustive check of the C4 x C2 x C2 lifting counterexample.

No external group library is used. All operations are coordinatewise moduli.
"""
from itertools import product
from math import lcm
import platform


def elements(mods):
    return tuple(product(*(range(m) for m in mods)))


def add(x, y, mods):
    return tuple((a + b) % m for a, b, m in zip(x, y, mods))


def closure(gens, mods):
    zero = (0,) * len(mods)
    seen, todo = {zero}, [zero]
    while todo:
        x = todo.pop()
        for g in gens:
            y = add(x, g, mods)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def order(x, mods):
    y, n = x, 1
    while any(y):
        y = add(y, x, mods)
        n += 1
    return n


def exponent(xs, mods):
    return lcm(*(order(x, mods) for x in xs))


def main():
    gm, qm = (4, 2, 2), (2, 2, 2)
    G, Q = elements(gm), elements(qm)
    def pi(g):
        return (g[0] % 2, g[1], g[2])
    fibers = {q: tuple(g for g in G if pi(g) == q) for q in Q}
    assert all(fibers.values())
    assert all(pi(add(g, h, gm)) == add(pi(g), pi(h), qm)
               for g, h in product(G, repeat=2))
    assert set(fibers[(0, 0, 0)]) == {(0, 0, 0), (2, 0, 0)}
    eG, eQ = exponent(G, gm), exponent(Q, qm)
    assert (eG, eQ) == (4, 2)
    a, b = (0, 1, 0), (0, 0, 1)
    assert len(closure((a, b), qm)) == 4
    lifts = [(x, y, exponent(closure((x, y), gm), gm))
             for x, y in product(fibers[a], fibers[b])]
    assert len(lifts) == 4 and all(e == 2 for _, _, e in lifts)
    counts = {"exponent_pairs": 0, "no_lift": 0,
              "independent_pairs": 0, "independent_no_lift": 0}
    for u, v in product(Q, repeat=2):
        U = closure((u, v), qm)
        if exponent(U, qm) != eQ:
            continue
        counts["exponent_pairs"] += 1
        independent = len(U) == 4
        counts["independent_pairs"] += int(independent)
        can_lift = any(exponent(closure((x, y), gm), gm) == eG
                       for x, y in product(fibers[u], fibers[v]))
        assert can_lift == bool(u[0] or v[0])
        counts["no_lift"] += int(not can_lift)
        counts["independent_no_lift"] += int(independent and not can_lift)
    assert counts == {"exponent_pairs": 63, "no_lift": 15,
                      "independent_pairs": 42, "independent_no_lift": 6}
    assert exponent(closure(((1, 0, 0), (0, 0, 0)), gm), gm) == eG
    print("Python", platform.python_version())
    print(f"|G|={len(G)}, |Q|={len(Q)}, exp(G)={eG}, exp(Q)={eQ}")
    print("specified lift exponents:", [e for _, _, e in lifts])
    for k, v in counts.items():
        print(f"{k}={v}")
    print("All checks passed; this is not a counterexample to the target.")


if __name__ == "__main__":
    main()
