"""Exact examples of prescribed pair lifting over cyclic coprime modules."""
from itertools import permutations, product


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


def test_repeated_simple_module():
    # V=(F5^2)^2, Q=S3 acting on each copy of the sum-zero space.
    Q = list(permutations(range(3)))
    e = (0, 1, 2)
    zero = (0, 0)
    U = list(product(range(5), repeat=2))
    W = list(product(range(5), repeat=4))
    def qm(q, r):
        return tuple(q[r[i]] for i in range(3))
    def act(q, v):
        src = (v[0], v[1], (-v[0]-v[1]) % 5)
        out = [0, 0, 0]
        for i in range(3):
            out[q[i]] = src[i]
        return tuple(out[:2])
    def plus(v, w):
        return tuple((a+b) % 5 for a, b in zip(v, w))
    def scale(v, t):
        return tuple((a*t) % 5 for a in v)
    def mul(x, y):
        q, a, b = x
        r, c, d = y
        return qm(q, r), plus(a, act(q, c)), plus(b, act(q, d))
    orbit = [act(q, (1, 0)) + act(q, (0, 1)) for q in Q]
    assert len(closure((0,)*4, plus, orbit)) == 625
    count = 0
    for q, r in product(Q, repeat=2):
        if len(closure(e, qm, (q, r))) != 6:
            continue
        D = {plus(s, scale(act(q, s), -1)) + plus(s, scale(act(r, s), -1)) for s in U}
        assert len(D) == 25
        first = next(w for w in W if w not in D)
        span = {plus(d, scale(first, t)) for d in D for t in range(5)}
        second = next(w for w in W if w not in span)
        assert len({plus(d, scale(second, t)) for d in span for t in range(5)}) == 625
        x = (q, first[:2], second[:2])
        y = (r, first[2:], second[2:])
        assert len(closure((e, zero, zero), mul, (x, y))) == 3750
        count += 1
    assert count == 18
    print(f"(F5^2)^2 : S3: all {count} generating quotient pairs PASS")


def test_quaternion_hall():
    # Q8 : C3^2, first coordinate cyclically permutes i,j,k.
    U = (1, 2, 3, 4, -1, -2, -3, -4)
    table = ((1, 2, 3, 4), (2, -1, 4, -3),
             (3, -4, -1, 2), (4, 3, -2, -1))
    def qm(x, y):
        return (1 if x*y > 0 else -1) * table[abs(x)-1][abs(y)-1]
    def rot(x, a):
        return x if abs(x) == 1 else (1 if x > 0 else -1) * (2 + (abs(x)-2+a) % 3)
    def mul(x, y):
        u, a, b = x
        v, c, d = y
        return qm(u, rot(v, a)), (a+c) % 3, (b+d) % 3
    assert len(closure(1, qm, tuple(rot(2, a) for a in range(3)))) == 8
    points = list(product(U, range(3), range(3)))
    assert all(mul(mul(x, y), z) == mul(x, mul(y, z)) for x, y, z in product(points, repeat=3))
    Q = list(product(range(3), repeat=2))
    count = 0
    for (a, b), (c, d) in product(Q, repeat=2):
        if (a*d-b*c) % 3 == 0:
            continue
        assert any(len(closure((1, 0, 0), mul, ((u, a, b), (v, c, d)))) == 72
                   for u, v in product(U, repeat=2))
        count += 1
    assert count == 48
    print(f"Q8 : C3^2: all {count} generating quotient pairs PASS")


if __name__ == "__main__":
    test_repeated_simple_module()
    test_quaternion_hall()
