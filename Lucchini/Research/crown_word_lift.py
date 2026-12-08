"""Lift PR #52's transfer rows to genuine forbidden fourth-power words.

Usage: python3 crown_word_lift.py membership_certificate.txt
The group marking and GF(4) encoding match PR #52. No dependencies.
"""
import argparse
import json
import random
from collections import Counter


def gf4(a, b):
    z = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return z ^ (7 if z & 4 else 0)


def matrix(a, b):
    return ((gf4(a[0], b[0]) ^ gf4(a[1], b[2])),
            (gf4(a[0], b[1]) ^ gf4(a[1], b[3])),
            (gf4(a[2], b[0]) ^ gf4(a[3], b[2])),
            (gf4(a[2], b[1]) ^ gf4(a[3], b[3])))


def decode(n):
    return tuple((n >> (2*i)) & 3 for i in range(4))


def encode(a):
    return sum(x << (2*i) for i, x in enumerate(a))


def det(w):
    a, b, c, d = decode(w)
    return gf4(a, d) ^ gf4(b, c)


class Crown:
    def __init__(self):
        h = [decode(i) for i in range(256) if det(i) == 1]
        assert len(h) == 60
        hi = {a: i for i, a in enumerate(h)}
        self.hm = [[hi[matrix(a, b)] for b in h] for a in h]
        def act(a, b):
            x, y, z, t = decode(b)
            return encode(tuple(gf4(a[i], u) ^ gf4(a[i+1], v)
                                for u, v in [(x, y), (z, t)] for i in [0, 2]))
        self.act = [[act(a, b) for b in range(256)] for a in h]
        self.e = hi[decode(65)] << 8
        gens = [self.e | 65, hi[decode(84)] << 8, hi[decode(148)] << 8]
        self.q = [self.e]
        self.idx = {self.e: 0}
        self.word = [()]
        self.right = []
        tree_edges = set()
        for i, q in enumerate(self.q):
            nn = []
            for j, g in enumerate(gens, 1):
                v = self.mul(q, g)
                if v not in self.idx:
                    self.idx[v] = len(self.q)
                    self.q.append(v)
                    self.word.append(self.word[i] + (j,))
                    tree_edges.add(3*i+j-1)
                nn.append(self.idx[v])
            self.right.append(nn)
        assert len(self.q) == 15360
        self.left = [[-1]*3 for _ in self.q]
        for i, nn in enumerate(self.right):
            for j, v in enumerate(nn):
                self.left[v][j] = i
        self.tree_edges = tree_edges

    def mul(self, a, b):
        h, w = divmod(a, 256)
        k, v = divmod(b, 256)
        return (self.hm[h][k] << 8) | (w ^ self.act[h][v])

    def forbidden_order(self, q):
        if q >> 8 == self.e >> 8 and det(q & 255):
            raise ValueError("good element in forbidden certificate")
        if q == self.e:
            return 1
        r = self.mul(q, q)
        if r == self.e:
            return 2
        if self.mul(r, r) == self.e:
            return 4
        raise ValueError("certificate outside 2-elements")

    def walk(self, v, w):
        for a in w:
            j = abs(a)-1
            if a > 0:
                yield 3*v+j, 1
                v = self.right[v][j]
            else:
                v = self.left[v][j]
                yield 3*v+j, -1
        return v

    def endpoint(self, v, w):
        for a in w:
            v = (self.right if a > 0 else self.left)[v][abs(a)-1]
        return v

    def word_from_edges(self, v, w):
        """The edge chain is yielded in its genuine traversal order."""
        end = self.endpoint(v, w)
        assert v == end
        return self.walk(v, w)


class Quotient:
    def __init__(self, g, q, k):
        self.g = g
        self.orb = [-1]*len(g.q)
        self.reps = []
        for i in range(len(g.q)):
            if self.orb[i] != -1:
                continue
            self.reps.append(i)
            v = i
            for _ in range(k):
                assert self.orb[v] == -1
                self.orb[v] = len(self.reps)-1
                v = g.idx[g.mul(q, g.q[v])]
            assert v == i
        self.right = [[self.orb[v] for v in g.right[i]] for i in self.reps]
        self.word = [None]*len(self.reps)
        self.word[0] = ()
        self.tree = set()
        queue = [0]
        for i in queue:
            for j, v in enumerate(self.right[i], 1):
                if self.word[v] is None:
                    self.word[v] = self.word[i]+(j,)
                    self.tree.add(3*i+j-1)
                    queue.append(v)
        assert len(queue) == len(self.reps)
        self.starts = [0]
        for _ in range(1, k):
            self.starts.append(g.idx[g.mul(q, g.q[self.starts[-1]])])

    def lifts(self, x):
        if x in self.tree:
            raise ValueError("quotient edge belongs to spanning tree")
        i, j = divmod(x, 3)
        f = self.right[i][j]
        w = self.word[i] + (j+1,) + tuple(-a for a in reversed(self.word[f]))
        # The root coset is <q>. If w ends at q^j, append tau^(1-j)
        # so the adjusted path cyclically visits every orbit vertex.
        # Undo the extra chain using signed powers of tau itself.
        e = self.starts.index(self.g.endpoint(0, w))
        tau = self.g.word[self.starts[1]]
        minus = tuple(-a for a in reversed(tau))
        w1 = w + (tau*(1-e) if e < 1 else minus*(e-1))
        assert self.g.endpoint(0, w1) == self.starts[1]
        yield 0, w1
        for _ in range(abs(e-1)):
            yield 0, tau if e > 1 else minus


class Replay:
    def __init__(self, g, seed):
        self.g = g
        self.chain = bytearray(3*len(g.q))
        self.u = self.v = self.c = 0
        rng = random.Random(seed)
        self.project = [(rng.getrandbits(64), rng.getrandbits(64))
                        for _ in range(len(self.chain))]

    def append_power(self, start, word):
        for edge, sign in self.g.word_from_edges(start, word*4):
            self.chain[edge] = (self.chain[edge]+sign) % 4
            if edge not in self.g.tree_edges:
                u, v = self.project[edge]
                # 64 simultaneous homomorphisms to D8. The canonical
                # image is a^u b^v with a,b two reflections per lane.
                self.c ^= (self.v & u) ^ ((v & u) if sign < 0 else 0)
                self.u ^= u
                self.v ^= v


def regenerate_words(path):
    with open(path) as f:
        for line in f:
            start, word = json.loads(line)
            yield start, tuple(word)


def export_signed_chords(g, stream, out, conjugates=False, sample=0, seed=2049):
    import struct
    chord = {e: i for i, e in enumerate(
        (e for e in range(3*len(g.q)) if e not in g.tree_edges), 1)}
    with open(out, "wb") as f:
        f.write(struct.pack("<I", len(chord)))
        def emit(start, word):
            letters = [sign*chord[e] for e, sign in g.word_from_edges(start, word*4)
                       if e in chord]
            f.write(struct.pack("<I" + "i"*len(letters), len(letters), *letters))
        emit(0, (1,))
        for start, word in regenerate_words(stream):
            emit(start, word)
        if conjugates:
            for v in g.right[0]:
                for start, word in regenerate_words(stream):
                    assert start == 0
                    emit(v, word)

        if sample:
            rng = random.Random(seed)
            forbidden = []
            for q in g.q:
                try:
                    if g.forbidden_order(q) > 1:
                        forbidden.append(q)
                except ValueError:
                    pass
            assert len(forbidden) == 3915
            def basis_word(edge):
                u, j = divmod(edge, 3)
                return g.word[u]+(j+1,)+tuple(-a for a in reversed(g.word[g.right[u][j]]))
            edges = list(chord)
            for i in range(sample):
                q = rng.choice(forbidden)
                w = g.word[g.idx[q]]
                for _ in range(i % 3):
                    w = basis_word(rng.choice(edges))+w
                assert g.endpoint(0, w) == g.idx[q]
                emit(0, w)


def constrain_lanes(g, stream, seed, certificate=True):
    """Use the abelian parities of all explicit word factors as constraints."""
    chords = [e for e in range(3*len(g.q)) if e not in g.tree_edges]
    index = {e: i for i, e in enumerate(chords)}
    pivots = [0]*len(chords)
    for start, word in regenerate_words(stream):
        row = 0
        for e, _ in g.word_from_edges(start, word*4):
            if e in index:
                row ^= 1 << index[e]
        while row:
            i = row.bit_length()-1
            if pivots[i]:
                row ^= pivots[i]
            else:
                pivots[i] = row
                break
    rng = random.Random(seed)
    values = []
    for i, row in enumerate(pivots):
        if not row:
            values.append((rng.getrandbits(64), rng.getrandbits(64)))
            continue
        row ^= 1 << i
        u = v = 0
        while row:
            k = row.bit_length()-1
            a, b = values[k]
            u ^= a
            v ^= b
            row ^= 1 << k
        values.append((u, v))
    project = [(0, 0)]*(3*len(g.q))
    for e, v in zip(chords, values):
        project[e] = v
    d = pivots.count(0)
    print("word-factor parity rank:", len(chords)-d,
          "quotient dimension:", d, "exterior upper bound:", d*(d-1)//2)
    p = Replay(g, seed)
    p.project = project
    center_parity_seen = 0
    center_per_lane = 0
    for start, word in regenerate_words(stream):
        old_c = p.c
        p.append_power(start, word)
        assert (p.u, p.v) == (0, 0)
        center_parity_seen |= old_c ^ p.c
        center_per_lane += (old_c ^ p.c).bit_count()
    target = Replay(g, seed)
    target.project = project
    target.append_power(0, (1,))
    assert (target.u, target.v) == (0, 0)
    if certificate:
        assert target.chain == p.chain
    delta = target.c ^ p.c
    if certificate:
        print(f"correction after parity projection: {delta:016x} ({delta.bit_count()}/64 nonzero)")
    print(f"target central lanes: {target.c:016x}; lanes killing all certificate factors:"
          f" {(~center_parity_seen) & ((1 << 64)-1):016x}; factor lane hits: {center_per_lane}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificate")
    ap.add_argument("--seed", type=int, default=2049)
    ap.add_argument("--word-stream", help="optional file of [start, generating word], one fourth power per line")
    ap.add_argument("--parity-quotient", action="store_true",
                    help="replay through projections killing factor abelian parities; requires --word-stream")
    ap.add_argument("--rows-only", action="store_true",
                    help="input holds valid selected rows, not a target membership certificate")
    ap.add_argument("--signed-chords", help="export target and lifted words as binary signed Schreier generators")
    ap.add_argument("--generator-conjugates", action="store_true",
                    help="append Q generator conjugates to the signed chord stream")
    ap.add_argument("--sample", type=int, default=0,
                    help="append this many deterministic genuine single/pair lift constraints")
    args = ap.parse_args()
    if (args.parity_quotient or args.signed_chords) and not args.word_stream:
        ap.error("--parity-quotient requires --word-stream")
    g = Crown()
    p = Replay(g, args.seed)
    counts = Counter()
    factors = Counter()
    key = None
    stream = open(args.word_stream, "w") if args.word_stream else None
    try:
        with open(args.certificate) as f:
            for line in f:
                kind, q, edge = map(int, line.split())
                counts[kind] += 1
                if kind == 1:
                    assert edge == -1 and g.forbidden_order(q) == 2
                    lifts = [(0, g.word[g.idx[q]])]
                elif kind in (2, 4):
                    if key != (q, kind):
                        assert g.forbidden_order(q) == kind
                        quot = Quotient(g, q, kind)
                        key = q, kind
                    lifts = quot.lifts(edge)
                else:
                    raise ValueError("unknown certificate row type")
                for v, w in lifts:
                    actual = g.q[g.endpoint(0, w)]
                    assert g.forbidden_order(actual) in (1, 2, 4)
                    p.append_power(v, w)
                    factors[kind] += 1
                    if stream:
                        stream.write(json.dumps([v, w], separators=(",", ":")) + "\n")
    finally:
        if stream:
            stream.close()
    if args.signed_chords:
        export_signed_chords(g, args.word_stream, args.signed_chords, args.generator_conjugates, args.sample, args.seed)
    if args.rows_only:
        print("relator rows (not a certificate):", dict(counts), "word factors:", dict(factors))
        if args.parity_quotient:
            constrain_lanes(g, args.word_stream, args.seed, certificate=False)
        return
    target = Replay(g, args.seed)
    target.append_power(0, (1,))
    assert target.chain == p.chain, "full 46,080-edge chain does not match mod 4"
    assert (target.u, target.v) == (p.u, p.v)
    delta = target.c ^ p.c
    print("all-edge mod-4 equality;", dict(counts), "rows;", dict(factors), "word factors")
    print(f"central correction in D8 lanes: {delta:016x} ({delta.bit_count()}/64 nonzero)")
    if args.parity_quotient:
        constrain_lanes(g, args.word_stream, args.seed)


if __name__ == "__main__":
    main()
