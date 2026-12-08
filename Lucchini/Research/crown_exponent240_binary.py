"""Exact mod-4 doubled-log membership via augmented binary rows (PR #74).
Input: #93 signed-chords stream, first record target, rest unsquared f^4.
Only R-conjugation is implicit. Input must exhaust F-conjugates and BAD
power tests before a survival result applies to the universal extension.
"""
import argparse
import random
import struct


def bits(a):
    while a:
        v = a & -a
        yield v.bit_length() - 1
        a ^= v


def parity(word):
    a = 0
    for x in word:
        a ^= 1 << (abs(x) - 1)
    return a


def projection(n, words):
    pivots = {}
    for w in words:
        a = parity(w)
        while a:
            j = a.bit_length() - 1
            if j not in pivots:
                pivots[j] = a
                break
            a ^= pivots[j]
    images, d = [], 0
    for j in range(n):
        if j not in pivots:
            images.append(1 << d)
            d += 1
        else:
            p = 0
            for i in bits(pivots[j] ^ (1 << j)):
                p ^= images[i]
            images.append(p)
    return images, d


def cross(a, b, d):
    # Free class-two exponent-four collection: diagonal carries, then
    # pairs (i,j), i<j, ordered by j; section is ascending basis letters.
    z = a & b
    for j in bits(a):
        z ^= (b & ((1 << j) - 1)) << (d + j*(j-1)//2)
    return z


def evaluate(word, images, d):
    a = z = 0
    for x in word:
        p = images[abs(x)-1]
        z ^= cross(a, p, d)
        if x < 0:
            z ^= cross(p, p, d)
        a ^= p
    return a, z


def gamma(a, n):
    # Sparse support of the full mod-2 doubled logarithm (not merely parity).
    indices = list(bits(a))
    out = set(indices)
    for k, j in enumerate(indices):
        out.update(n + j*(j-1)//2 + i for i in indices[:k])
    return out


class Basis:
    def __init__(self):
        self.odd = {}
        self.central = {}

    def reduce(self, a, z, insert=False):
        a = set(a)
        while a:
            p = max(a)
            if p not in self.odd:
                if insert:
                    self.odd[p] = (a, z)
                return False
            b, t = self.odd[p]
            a ^= b
            z ^= t
        while z:
            p = z.bit_length() - 1
            if p not in self.central:
                if insert:
                    self.central[p] = z
                return False
            z ^= self.central[p]
        return True


def solve(n, target, words):
    """words: callable returning a fresh iterator over the same relation words."""
    images, d = projection(n, words())
    basis = Basis()
    def row(w):
        a, z = evaluate(w, images, d)
        if a:
            raise ValueError('word has parity outside the relation span')
        return gamma(parity(w), n), z
    count = 0
    for w in words():
        basis.reduce(*row(w), insert=True)
        count += 1
    if evaluate(target, images, d)[0]:
        member = False  # target parity outside B => impossible already
    else:
        member = basis.reduce(*row(target))
    return member, (count, d, len(basis.odd), len(basis.central))


def records(path):
    with open(path, 'rb') as f:
        n, = struct.unpack('<I', f.read(4))
        while True:
            header = f.read(4)
            if not header:
                break
            k, = struct.unpack('<I', header)
            w = struct.unpack('<'+'i'*k, f.read(4*k))
            if any(x == 0 or abs(x) > n for x in w):
                raise ValueError('invalid signed generator')
            yield w


def direct_log(w, n):
    # Independent ordinary normal-form collection, with integral abelian
    # exponents reduced mod 4 and commutator exponents reduced mod 2.
    a = [0]*n
    c = [[0]*n for _ in range(n)]
    for x in w:
        i = abs(x)-1
        for j in range(i+1, n):
            c[j][i] ^= a[j] & 1
        a[i] = (a[i] + (1 if x > 0 else -1)) % 4
    return tuple(a + [(2*c[j][i]+a[i]*a[j])%4
                       for j in range(n) for i in range(j)])


def direct_span(words, n):
    N = n + n*(n-1)//2
    rows = [direct_log(w, n) for w in words]
    # Include every R-conjugation correction 2*(a wedge e_j).
    for w in words:
        a = parity(w)
        for j in range(n):
            rows.append((0,)*n + tuple(2*(((a>>i)&1)*(k==j)
                         ^ ((a>>k)&1)*(i==j))
                         for k in range(n) for i in range(k)))
    span = {(0,)*N}
    for r in rows:
        if r not in span:
            span = {tuple((x+i*y)%4 for x,y in zip(v,r))
                    for v in span for i in range(4)}
    return span


def self_test():
    rng = random.Random(2049)
    comparisons = 0
    for n in (1,2,3):
        letters = tuple(range(1,n+1)) + tuple(range(-n,0))
        def word():
            return tuple(rng.choice(letters) for _ in range(rng.randrange(9)))
        for _ in range(120):
            ws = [word() for _ in range(rng.randrange(8))]
            span = direct_span(ws,n)
            for t in [word() for _ in range(3)] + [w*2 for w in [word() for _ in range(3)]]:
                got, _ = solve(n,t,lambda:iter(ws))
                assert got == (direct_log(t,n) in span), (n,ws,t,got)
                comparisons += 1
    # Even target: keeping only the projected residual gives a false positive.
    ws = [(1,2,2)]
    t = (2,2)
    p,d = projection(2,ws)
    assert evaluate(ws[0],p,d)[1] == evaluate(t,p,d)[1] != 0
    assert not solve(2,t,lambda:iter(ws))[0]
    assert direct_log(t,2) not in direct_span(ws,2)
    print(f'PASS: {comparisons} independent mod-4 membership comparisons; nuisance-row control')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stream', nargs='?')
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    if args.self_test:
        self_test()
    if args.stream:
        with open(args.stream,'rb') as f:
            n, = struct.unpack('<I',f.read(4))
        target = next(records(args.stream))
        def words():
            it = records(args.stream)
            next(it)
            yield from it
        member, stats = solve(n,target,words)
        print('rows, projected rank, nuisance rank, residual rank:', *stats)
        print('MEMBER' if member else 'SURVIVES INPUT ONLY')
        return 0 if member else 2
    if not args.self_test:
        parser.error('provide a stream or --self-test')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
