"""Finite relation-module test. Default: small checks only; --case full is expensive."""
from itertools import product
from collections import deque, Counter
import argparse
import time


def add(x, y):
    a, b = x
    c, d = y
    return a ^ c, b ^ d ^ (a & c)


def neg(x):
    return x[0], x[1] ^ x[0]


def scale(x, k):
    return ((0, 0), x, (0, x[0]), neg(x))[k % 4]


def pivot(x):
    z = x[0] | x[1]
    return (z & -z).bit_length() - 1


class Span:
    """Row span over Z/4, with doubling of nonunit pivot rows."""
    def __init__(self):
        self.rows = {}

    def insert(self, x):
        while x != (0, 0):
            i = pivot(x)
            a = ((x[0] >> i) & 1) + 2 * ((x[1] >> i) & 1)
            if i not in self.rows:
                if a == 3:
                    x, a = neg(x), 1
                self.rows[i] = (a, x)
                if a == 2:
                    self.insert(scale(x, 2))
                return
            b, y = self.rows[i]
            if b == 1:
                x = add(x, scale(y, -a))
            elif a == 2:
                x = add(x, neg(y))
            else:
                if a == 3:
                    x = neg(x)
                self.rows[i] = (1, x)
                x = y

    def contains(self, x):
        while x != (0, 0):
            i = pivot(x)
            a = ((x[0] >> i) & 1) + 2 * ((x[1] >> i) & 1)
            if i not in self.rows:
                return False
            b, y = self.rows[i]
            if b == 2 and a != 2:
                return False
            x = add(x, scale(y, -a if b == 1 else -1))
        return True


def cover(identity, gens, multiply, forbidden, witness):
    """True means the witness is killed; False means it survives all rows."""
    paths = {identity: ()}
    queue = deque([identity])
    tree = set()
    while queue:
        g = queue.popleft()
        for i, s in enumerate(gens):
            h = multiply(g, s)
            if h not in paths:
                paths[h] = paths[g] + ((g, i, 1),)
                tree.add((g, i))
                queue.append(h)
    chords = {
        (g, i): j for j, (g, i) in enumerate(
            (g, i) for g in paths for i in range(len(gens))
            if (g, i) not in tree
        )
    }
    basis = [
        paths[g] + ((g, i, 1),) +
        tuple((v, j, -a) for v, j, a in paths[multiply(g, gens[i])])
        for g, i in chords
    ]

    def norm(q, path):
        z = (0, 0)
        power = identity
        for _ in range(4):
            for g, i, a in path:
                j = chords.get((multiply(power, g), i))
                if j is not None:
                    z = add(z, scale((1 << j, 0), a))
            power = multiply(power, q)
        assert power == identity
        return z

    target = norm(witness, paths[witness])
    span = Span()
    start = time.monotonic()
    qs = [q for q in paths if q != identity and forbidden(q)]
    for num, q in enumerate(qs, 1):
        span.insert(norm(q, paths[q]))
        for c in basis:
            span.insert(norm(q, c))
        if span.contains(target):
            print("KILLED", len(paths), len(chords), "processed", num,
                  "of", len(qs), "elapsed", time.monotonic() - start, flush=True)
            return True
    print("SURVIVES", len(paths), len(chords), "processed", len(qs),
          "elapsed", time.monotonic() - start, flush=True)
    return False


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7
    return r


def mm(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return (mul(a, e) ^ mul(b, g), mul(a, f) ^ mul(b, h),
            mul(c, e) ^ mul(d, g), mul(c, f) ^ mul(d, h))


def act(A, v):
    a, b, c, d = A
    e, f = v
    return mul(a, e) ^ mul(b, f), mul(c, e) ^ mul(d, f)


I, A, B = (1, 0, 0, 1), (1, 1, 0, 1), (0, 2, 3, 1)
A2 = (1, 2, 0, 1)
zero = ((0, 0), (0, 0))
e = zero, I
w = ((1, 0), (0, 1)), I
u = ((1, 0), (0, 0)), I
v = ((0, 0), (0, 1)), I


def full(w):
    return (mul(w[0][0], w[1][1]) ^ mul(w[0][1], w[1][0])) != 0


def mulq(g, k):
    w, h = g
    v, j = k
    return tuple(tuple(a ^ b for a, b in zip(x, act(h, y)))
                 for x, y in zip(w, v)), mm(h, j)


def bad(q):
    w, h = q
    return not full(w) if h == I else mm(h, h) == I


def counts():
    H = {I}
    todo = deque([I])
    while todo:
        h = todo.popleft()
        for s in (A, B):
            hs = mm(h, s)
            if hs not in H:
                H.add(hs)
                todo.append(hs)
    assert len(H) == 60
    V = list(product(range(4), repeat=2))
    W = list(product(V, repeat=2))
    involutions = [h for h in H if h != I and mm(h, h) == I]
    assert len(involutions) == 15
    off = Counter()
    for h in involutions:
        for w in W:
            off[2 if all(act(h, x) == x for x in w) else 4] += 1
    assert off == {2: 240, 4: 3600}
    assert sum(map(full, W)) == 180
    print("H", len(H), "Q", len(H) * len(W),
          "full", sum(map(full, W)), "deficient", len(W) - sum(map(full, W)),
          "off-base", dict(off), "cycle rank", 2 * len(H) * len(W) + 1)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--case", choices=["small", "full", "larger"],
                        default="small")
    args = parser.parse_args()
    counts()
    if args.case == "full":
        cover(e, [(zero, A), (zero, B), w], mulq, bad, w)
        return
    if args.case == "larger":
        z = ((0, 1), (0, 0)), I
        cover(e, [(zero, A), (zero, A2), u, z, v], mulq, bad, w)
        return
    assert not cover(0, [1, 2], lambda a, b: a ^ b, lambda q: q in (1, 2), 3)
    assert cover(0, [1, 2], lambda a, b: a ^ b, lambda q: True, 3)
    print("F2-subfield", flush=True)
    assert not cover(e, [(zero, A), (zero, (0, 1, 1, 1)), w], mulq, bad, w)
    print("U-orbit", flush=True)
    assert not cover(e, [(zero, A), (zero, A2), w], mulq, bad, w)
    print("U-coordinates", flush=True)
    assert not cover(e, [(zero, A), (zero, A2), u, v], mulq, bad, w)


if __name__ == "__main__":
    main()
