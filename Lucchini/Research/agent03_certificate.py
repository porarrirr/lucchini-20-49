"""Independent class-two exponent-four certificate replay (stdlib only).
See research/strategies/agent03-augmented-certificates.md for the contract.
"""
import argparse
import json


def need(condition, message):
    if not condition:
        raise ValueError(message)


def inv(w):
    return tuple(-x for x in reversed(w))


class Span:
    def __init__(self):
        self.rows = {}

    def reduce(self, x):
        residual = 0
        while x:
            p = x.bit_length() - 1
            if p in self.rows:
                x ^= self.rows[p]
            else:
                residual ^= 1 << p
                x ^= 1 << p
        return residual

    def add(self, x):
        while x:
            p = x.bit_length() - 1
            if p not in self.rows:
                self.rows[p] = x
                return True
            x ^= self.rows[p]
        return False

    def separator(self, x):
        residual = self.reduce(x)
        need(residual != 0, "target is in the proposed killing space")
        mask = 1 << (residual.bit_length() - 1)
        for p, row in sorted(self.rows.items()):
            if (row & mask).bit_count() % 2:
                mask ^= 1 << p
        need((mask & x).bit_count() % 2 == 1, "separator target mismatch")
        need(all((mask & r).bit_count() % 2 == 0 for r in self.rows.values()),
             "separator row mismatch")
        return mask


class Cover:
    def __init__(self, right):
        self.right = right
        self.N = N = len(right)
        need(N > 0 and len(right[0]) > 0, "empty marking")
        self.k = k = len(right[0])
        need(all(len(r) == k for r in right), "nonrectangular marking")
        self.back = [[0] * k for _ in right]
        for j in range(k):
            need(sorted(r[j] for r in right) == list(range(N)), "not a permutation")
            for v, r in enumerate(right):
                self.back[r[j]][j] = v
        self.words = [None] * N
        self.words[0] = ()
        queue, tree = [0], set()
        for v in queue:
            for j, u in enumerate(right[v]):
                if self.words[u] is None:
                    self.words[u] = self.words[v] + (j + 1,)
                    queue.append(u)
                    tree.add((v, j))
        need(len(queue) == N, "marking not transitive")
        self.edges = [(v, j) for v in range(N) for j in range(k) if (v, j) not in tree]
        self.chord = {e: i for i, e in enumerate(self.edges)}
        self.generators = [self.words[v] + (j + 1,) + inv(self.words[right[v][j]])
                           for v, j in self.edges]
        # Existence of commuting left generator permutations makes this a
        # regular Cayley action, rather than an arbitrary coset graph.
        self.left = [[self.endpoint(s, w) for w in self.words] for s in right[0]]
        for L in self.left:
            need(sorted(L) == list(range(N)), "left map not bijective")
            need(all(L[right[v][j]] == right[L[v]][j] for v in range(N) for j in range(k)),
                 "marking is not a regular quotient")

    def word(self, w):
        need(all(type(x) is int and 1 <= abs(x) <= self.k for x in w), "invalid free letter")
        return tuple(w)

    def walk(self, v, w):
        for x in w:
            j = abs(x) - 1
            if x > 0:
                yield (v, j), False
                v = self.right[v][j]
            else:
                v = self.back[v][j]
                yield (v, j), True

    def endpoint(self, v, w):
        for x in w:
            v = (self.right if x > 0 else self.back)[v][abs(x) - 1]
        return v

    def representatives(self, forbidden):
        unseen = set(forbidden)
        while unseen:
            q = min(unseen)
            yield q
            orbit, seen = [q], {q}
            for v in orbit:
                for j, L in enumerate(self.left):
                    u = self.back[L[v]][j]
                    need(u in forbidden, "forbidden set not conjugacy invariant")
                    if u not in seen:
                        seen.add(u)
                        orbit.append(u)
            unseen.difference_update(seen)


class Collector:
    def __init__(self, cover, d, columns):
        self.g, self.d, self.cols = cover, d, columns
        self.n = len(cover.edges)
        need(type(d) is int and 0 <= d <= self.n and len(columns) == self.n, "bad dimensions")
        need(all(type(x) is int and 0 <= x < 1 << d for x in columns), "bad projection column")
        basis = Span()
        self.chosen = [i for i, x in enumerate(columns) if basis.add(x)]
        need(len(self.chosen) == d, "projection not onto")

    def project(self, a):
        u = 0
        while a:
            b = a & -a
            u ^= self.cols[b.bit_length() - 1]
            a ^= b
        return u

    def cocycle(self, u, v):
        z = u & v
        while u:
            b = u & -u
            j = b.bit_length() - 1
            z ^= (v & (b - 1)) << (self.d + j * (j - 1) // 2)
            u ^= b
        return z

    def mul(self, x, y):
        a, u, z = x
        b, v, t = y
        return a ^ b, u ^ v, z ^ t ^ self.cocycle(u, v)

    def inverse(self, x):
        a, u, z = x
        return a, u, z ^ self.cocycle(u, u)

    def evaluate(self, w, start=0):
        need(self.g.endpoint(start, w) == start, "word is not a relation loop")
        x = (0, 0, 0)
        for edge, negative in self.g.walk(start, w):
            i = self.g.chord.get(edge)
            if i is not None:
                y = (1 << i, self.cols[i], 0)
                x = self.mul(x, self.inverse(y) if negative else y)
        return x

    def packed(self, x):
        a, u, z = x
        need(u == 0, "killing-space word not in central compressed preimage")
        return a | (z << self.n)


def verify(data):
    g = Cover(data["right"])
    c = Collector(g, data["dimension"], data["columns"])
    forbidden = set(data["forbidden"])
    need(0 in forbidden and all(type(q) is int and 0 <= q < g.N for q in forbidden),
         "bad forbidden set")
    need(all(g.endpoint(0, g.words[q] * 4) == 0 for q in forbidden), "forbidden order >4")
    reps = list(g.representatives(forbidden))

    def factor(start, word):
        need(type(start) is int and 0 <= start < g.N, "bad conjugate vertex")
        w = g.word(word)
        need(g.endpoint(0, w) in forbidden, "not a genuine forbidden power")
        return g.words[start] + w * 4 + inv(g.words[start])

    frame, fs = [], Span()
    for start, w in data["frame"]:
        w = factor(start, w)
        a, u, _ = c.evaluate(w)
        need(u == 0 and fs.add(a), "invalid or dependent compression frame")
        frame.append(w)
    need(len(frame) == c.n - c.d, "frame does not span the projection kernel")
    target = c.evaluate(g.word(data["target"]))
    if data["mode"] == "member":
        x = (0, 0, 0)
        for start, w, sign in data["factors"]:
            need(type(sign) is int and sign in (-1, 1), "bad factor sign")
            y = c.evaluate(factor(start, w))
            x = c.mul(x, y if sign == 1 else c.inverse(y))
        need(x == target, "literal product does not equal target in compressed group")
        return {"mode": "member", "frame_rank": len(frame)}
    need(data["mode"] == "nonmember", "unknown mode")
    for w in frame:
        for s in g.right[0]:
            need(c.evaluate(w, s)[1] == 0, "projection kernel not invariant")
    # Extra arbitrary relation words are allowed: killing extra elements
    # cannot manufacture a nonmembership witness. Verify normality anyway.
    words = frame + [g.word(w) for w in data["kill_words"]]
    S = Span()
    for w in words:
        S.add(c.packed(c.evaluate(w)))
    for w in words:
        for s in g.right[0]:
            need(S.reduce(c.packed(c.evaluate(w, s))) == 0, "killing space not normal")
    basis = [g.generators[i] for i in c.chosen]
    tests = 0
    for q in reps:
        if q == 0:
            continue  # kernel exponent four, by construction
        t = g.words[q]
        for prefix in [()] + basis:
            need(S.reduce(c.packed(c.evaluate((prefix + t) * 4))) == 0,
                 "constant/single forbidden test failed")
            tests += 1
        for a in basis:
            for b in basis:
                need(S.reduce(c.packed(c.evaluate((a + b + t) * 4))) == 0,
                     "ordered-pair forbidden test failed")
                tests += 1
    if target[1]:
        i = target[1].bit_length() - 1
        mask = sum(((v >> i) & 1) << j for j, v in enumerate(c.cols))
    else:
        mask = S.separator(c.packed(target))
    return {"mode": "nonmember", "frame_rank": len(frame), "killing_rank": len(S.rows),
            "forbidden_tests": tests, "separator_hex": hex(mask)}


def self_test():
    # C2 with two marked generators; the second maps to identity.
    base = dict(right=[[1, 0], [0, 1]], dimension=3, columns=[1, 2, 4],
                frame=[], target=[1] * 4)
    a = dict(base, forbidden=[0], mode="nonmember", kill_words=[])
    need(verify(a)["mode"] == "nonmember", "C2 survival")
    b = dict(base, forbidden=[0, 1], mode="member", factors=[[0, [1], 1]])
    need(verify(b)["mode"] == "member", "C2 membership")
    # C4 with one marked generator: its fourth power is the sole Schreier
    # generator. Compression kills its square, not its raw parity.
    z = dict(right=[[1], [2], [3], [0]], dimension=0, columns=[0], forbidden=[0, 1, 2, 3],
             frame=[[0, [1]]], target=[1] * 8, mode="member", factors=[])
    need(verify(z)["mode"] == "member", "C4 compressed membership")
    for bad in [dict(a, forbidden=[0, 1]), dict(b, factors=[]), dict(z, frame=[]),
                dict(a, kill_words=[[1] * 4]), dict(a, right=[[1, 0], [1, 1]])]:
        try:
            verify(bad)
        except ValueError:
            continue
        raise ValueError("malformed certificate accepted")
    print("PASS: 3 positive and 5 rejection controls")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate", nargs="?")
    p.add_argument("--self-test", action="store_true")
    args = p.parse_args()
    if args.self_test:
        self_test()
    else:
        need(args.certificate is not None, "supply a certificate or --self-test")
        with open(args.certificate, encoding="utf-8") as f:
            print(json.dumps(verify(json.load(f)), sort_keys=True))


if __name__ == "__main__":
    main()
