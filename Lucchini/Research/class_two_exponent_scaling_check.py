"""Exact toy check of even power scaling in free class-two rank two."""
from itertools import product
from random import Random


def mul(u, v, m):
    a, b, c = u
    d, e, f = v
    return ((a+d) % m, (b+e) % m, (c+f+a*e) % m)


def power(u, n, m):
    a, b, c = u
    return (n*a % m, n*b % m, (n*c+n*(n-1)//2*a*b) % m)


def subgroup(gens, m):
    seen = {(0, 0, 0)}
    todo = [(0, 0, 0)]
    for v in todo:
        for g in gens:
            w = mul(v, g, m)
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return seen


def normal_power_subgroup(seeds, n):
    m = 4*n
    # In this quotient all 4n-th powers generate <z^(2n)>.
    gens = [(0, 0, 2*n)]
    for t in seeds:
        a, b, c = power(t, n, m)
        gens.extend(((a,b,c), (0,0,a), (0,0,b)))
    return subgroup(gens, m)


def main():
    rng = Random(2049)
    words = list(product(range(-2, 3), repeat=3))
    trials = 150
    for _ in range(trials):
        seeds = [tuple(rng.randrange(-5, 6) for _ in range(3))
                 for _ in range(rng.randrange(5))]
        sets = [normal_power_subgroup(seeds, n) for n in (2,4,8)]
        for w in words:
            vals = [power(w,n,4*n) in s for n,s in zip((2,4,8),sets)]
            assert vals[0] == vals[1] == vals[2], (seeds,w,vals)
    print(f'PASS: {trials} seed sets, {len(words)*trials} words, n=2,4,8')


if __name__ == '__main__':
    main()
