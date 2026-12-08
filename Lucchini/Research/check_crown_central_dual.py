"""Replay and challenge a restricted exponent-120 central separator.

The map is from the free relation kernel R; verification on a finite input
list does not assert that it descends through the full normal closure in F.
"""
import argparse
import random
import struct
from pathlib import Path

from crown_word_lift import Crown


def decode_vector(words):
    return sum(int(w, 16) << (64*i) for i, w in enumerate(words))


class Dual:
    def __init__(self, path):
        with open(path) as stream:
            tag, d, n = stream.readline().split()
            if tag != "crown-central-dual-v1":
                raise ValueError("wrong dual format")
            self.d, self.n = int(d), int(n)
            self.square = decode_vector(stream.readline().split())
            self.cross = [decode_vector(stream.readline().split())
                          for _ in range(self.d)]
            self.image = []
            for _ in range(self.n):
                z, *word = stream.readline().split()
                v = decode_vector(word)
                if z not in ("0", "1") or v.bit_length() > self.d:
                    raise ValueError("invalid generator image")
                mask = (self.square & v) ^ sum(
                    ((r & v).bit_count() % 2) << i for i, r in enumerate(self.cross))
                self.image.append((v, int(z), mask, (mask & v).bit_count() % 2))
            if stream.read().strip():
                raise ValueError("trailing dual data")
        if (self.square.bit_length() > self.d or
                any(r.bit_length() > i for i, r in enumerate(self.cross))):
            raise ValueError("invalid square or lower-triangular commutator mask")

    def evaluate(self, word):
        v = z = 0
        for a in word:
            w, y, mask, diagonal = self.image[abs(a)-1]
            z ^= y ^ ((mask & v).bit_count() % 2)
            if a < 0:
                z ^= diagonal
            v ^= w
        return v, z


def words(path, n):
    with open(path, "rb") as f:
        if f.read(4) != struct.pack("<I", n):
            raise ValueError("rank mismatch")
        while hdr := f.read(4):
            k, = struct.unpack("<I", hdr)
            w = struct.unpack("<" + "i"*k, f.read(4*k))
            if any(a == 0 or abs(a) > n for a in w):
                raise ValueError("invalid Schreier letter")
            yield w


def verify(dual, path):
    source = words(path, dual.n)
    if dual.evaluate(next(source)) != (0, 1):
        raise ValueError("dual does not separate the target")
    count = 0
    for count, w in enumerate(source, 1):
        if dual.evaluate(w) != (0, 0):
            raise ValueError(f"dual fails input relator {count}")
    print(f"VERIFIED separator: {count} restricted relators vanish, target maps to 1",
          flush=True)
    return count


def hunt(dual, args):
    g = Crown()
    chord = {e: i for i, e in enumerate(
        (e for e in range(3*len(g.q)) if e not in g.tree_edges), 1)}
    assert len(chord) == dual.n
    bad = []
    for q in g.q:
        try:
            if g.forbidden_order(q) > 1:
                bad.append(q)
        except ValueError:
            pass
    assert len(bad) == 3915
    rng = random.Random(args.seed)
    edges = list(chord)

    def basis_word(edge):
        u, j = divmod(edge, 3)
        return (g.word[u]+(j+1,)+
                tuple(-a for a in reversed(g.word[g.right[u][j]])))

    def trial(q, v, w):
        assert g.endpoint(0, w) == g.idx[q]
        return tuple(sign*chord[e] for e, sign in g.word_from_edges(v, w*4)
                     if e in chord)

    def candidates():
        for q in bad:  # all constant rows at 4 marked starting vertices
            for v in [0, *g.right[0]]:
                yield trial(q, v, g.word[g.idx[q]])
        for i in range(args.trials):
            q = rng.choice(bad)
            w = g.word[g.idx[q]]
            for _ in range(1+i%2):
                w = basis_word(rng.choice(edges))+w
            yield trial(q, rng.randrange(len(g.q)), w)

    cut = set()
    tested = 0
    for tested, w in enumerate(candidates(), 1):
        if dual.evaluate(w) != (0, 0):
            cut.add(w)
        if len(cut) >= args.limit:
            break
    print(f"CHALLENGE: {len(cut)} distinct genuine forbidden relators rejected "
          f"in {tested} candidates", flush=True)
    # Place cuts immediately after the target for early central elimination.
    with open(args.cut, "wb") as f, open(args.words, "rb") as original:
        f.write(original.read(4))
        hdr = original.read(4)
        length, = struct.unpack("<I", hdr)
        f.write(hdr+original.read(4*length))
        for word in sorted(cut):
            f.write(struct.pack("<I" + "i"*len(word),len(word),*word))
        while blob := original.read(1_048_576):
            f.write(blob)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("words", type=Path)
    parser.add_argument("dual", type=Path)
    parser.add_argument("--cut", type=Path, help="write new input with violated genuine rows")
    parser.add_argument("--trials", type=int, default=100000)
    parser.add_argument("--limit", type=int, default=10000)
    parser.add_argument("--seed", type=int, default=2050)
    args = parser.parse_args()
    dual = Dual(args.dual)
    verify(dual,args.words)
    if args.cut:
        if args.cut.resolve() in (args.words.resolve(),args.dual.resolve()):
            parser.error("cut output must not overwrite an input")
        hunt(dual,args)


if __name__ == "__main__":
    main()
