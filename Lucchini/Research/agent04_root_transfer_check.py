"""Sharpness checks for the class-two square-root transfer (finite images).
No crown calculation; Python standard library only.
"""
from itertools import product
from collections import deque


def run(k, a_mod, c_mod, marked, target, normal):
    G = list(product(range(a_mod), range(a_mod), range(c_mod)))
    e = (0, 0, 0)

    def mul(u, v):
        a, b, c = u
        d, f, g = v
        return ((a+d) % a_mod, (b+f) % a_mod, (c+g-k*b*d) % c_mod)

    def power(u, n):
        a, b, c = u
        return (n*a % a_mod, n*b % a_mod,
                (n*c-k*a*b*n*(n-1)//2) % c_mod)

    def subgroup(seed):
        seed = set(seed)
        seen = {e}
        todo = deque([e])
        while todo:
            u = todo.popleft()
            for v in seed:
                w = mul(u, v)
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
        return seen

    seeds = set(marked) | {power(u, 4) for u in G}
    if normal:
        seeds = {mul(mul(power(g, -1), s), g) for s in seeds for g in G}
    d1 = subgroup(seeds)
    d2 = subgroup(power(s, 2) for s in seeds)
    assert target not in d1 and power(target, 2) in d2
    assert power(target, 2) == mul(power(marked[0], 2), power(marked[1], 2))
    print(f'PASS k={k} normal={normal}: |G|={len(G)}, |D1|={len(d1)}, '
          f'|D2|={len(d2)}, target={target}, square={power(target, 2)}')


if __name__ == '__main__':
    # Integral parent [x,y]=z^2, torsion-free but not free class two.
    run(2, 8, 8, [(1, 0, 0), (0, 1, 0)], (1, 1, 1), True)
    # Integral free class-two parent, but relator set is not conjugacy invariant.
    run(1, 8, 8, [(2, 0, 0), (0, 1, 0)], (2, 1, 1), False)
