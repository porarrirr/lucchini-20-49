from itertools import permutations, product
from math import lcm
import sys

# C4 x S3, permutations act by composition (left after right).
I = (0, 1, 2)
S3 = tuple(permutations(range(3)))

def mul(x, y, m):
    return ((x[0] + y[0]) % m, tuple(x[1][i] for i in y[1]))

def closure(gens, m):
    seen = {(0, I)}
    todo = list(seen)
    while todo:
        x = todo.pop()
        for y in gens:
            z = mul(x, y, m)
            if z not in seen:
                seen.add(z)
                todo.append(z)
    return seen

def order(x, m):
    y = (0, I)
    for n in range(1, m * 6 + 1):
        y = mul(y, x, m)
        if y == (0, I):
            return n
    raise AssertionError('order not found')

def exponent(group, m):
    return lcm(*(order(x, m) for x in group))

def pi(x):
    return (x[0] % 2, x[1])

def main():
    G = set(product(range(4), S3))
    Q = set(product(range(2), S3))
    N = {x for x in G if pi(x) == (0, I)}
    a, b = (0, (1, 0, 2)), (0, (1, 2, 0))
    H = closure((a, b), 2)
    P = {x for x in G if pi(x) in H}
    assert len(G) == 24 and len(Q) == 12 and len(N) == 2
    assert len(H) == 6 and len(P) == 12
    assert exponent(G, 4) == 12
    assert exponent(Q, 2) == exponent(H, 2) == exponent(P, 4) == 6
    results = []
    for x, y in product(sorted(G), repeat=2):
        if pi(x) == a and pi(y) == b:
            K = closure((x, y), 4)
            assert {pi(z) for z in K} == H
            results.append(exponent(K, 4))
    assert results == [6] * 4
    assert closure(((1, b[1]), a), 4) == G
    print('Python', sys.version.split()[0])
    print('G order/exponent: 24/12; Q: 12/6; H: 6/6; preimage: 12/6')
    print('All four ordered lift-pair exponents:', results)
    print('A two-generator pair for G verified.')

if __name__ == '__main__':
    main()
