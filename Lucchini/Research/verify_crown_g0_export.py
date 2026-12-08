"""Direct replay of an exported #149 wreath candidate; no elimination logic."""

from argparse import ArgumentParser
from collections import deque
from pathlib import Path
from struct import iter_unpack


def need(ok, desc):
    if not ok:
        raise ValueError(desc)


def load(path):
    blob = Path(path).read_bytes()
    need(blob[:8] == b"CROWN38\0", "wrong format")
    n, d, z, *c = (x for x, in iter_unpack("<Q", blob[8:]))
    need((n, d, z) == (15360, 3, 35), "wrong dimensions")
    need(len(c) == 60 + 3 + 64 + n*(d+d+z), "wrong length or trailing data")
    h = c[:60]
    gen = c[60:63]
    coc = [c[63+8*i:63+8*(i+1)] for i in range(8)]
    need(all(s < 1 << z for v in coc for s in v), "cocycle not within width")
    data = c[127:]
    need(all(x < 1 << (d+z) for x in data), "label outside width")
    blocks = [data[i:i+n] for i in range(0,len(data),n)]
    return h, gen, coc, blocks[:d], blocks[d:]


def digits(x):
    return [(x >> (2*i)) & 3 for i in range(4)]


def pack(x):
    return sum(a << (2*i) for i, a in enumerate(x))


def fm(x,y):
    r = 0
    for i in range(2):
        if (y >> i) & 1:
            r ^= x << i
    return (r ^ 7) if r & 4 else r


class Crown:
    def __init__(self, h, gen):
        self.n = 15360
        self.gen = gen
        self.h = h
        valid = [x for x in range(256) if self.det(x) == 1]
        need(sorted(h) == valid and h[0] == 65, "complement list mismatch")
        idx = {x:i for i,x in enumerate(h)}
        self.hm = [
            [idx[pack((fm(a,e)^fm(b,g), fm(a,f)^fm(b,j),
                       fm(c,e)^fm(d,g), fm(c,f)^fm(d,j)))]
             for e,f,g,j in map(digits,h)]
            for a,b,c,d in map(digits,h)
        ]
        self.act = [
            [pack((fm(a,p)^fm(b,q), fm(c,p)^fm(d,q),
                   fm(a,r)^fm(b,s), fm(c,r)^fm(d,s)))
             for p,q,r,s in map(digits,range(256))]
            for a,b,c,d in map(digits,h)
        ]
        self.inv_h = [row.index(0) for row in self.hm]
        need(gen == [512,768,65], "marking mismatch")
        self.words = {0: ()}
        stack = deque([0])
        while stack:
            x = stack.popleft()
            for i, s in enumerate(gen,1):
                y = self.mul(x,s)
                if y not in self.words:
                    self.words[y] = self.words[x] + (i,)
                    stack.append(y)
        need(len(self.words) == self.n, "not generated")
        self.left = {}

    @staticmethod
    def det(w):
        a,b,c,d = digits(w)
        return fm(a,d) ^ fm(b,c)

    def mul(self,a,b):
        i, x = divmod(a,256)
        j, y = divmod(b,256)
        return self.hm[i][j]*256 + (x ^ self.act[i][y])

    def inv(self,a):
        h,w = divmod(a,256)
        j = self.inv_h[h]
        return j*256 + self.act[j][w]

    def shift(self, q):
        if q not in self.left:
            self.left[q] = [self.mul(q,x) for x in range(self.n)]
        return self.left[q]

    def bad_reps(self):
        all_bad = set()
        for g in range(1,self.n):
            g2 = self.mul(g,g)
            if self.mul(g2,g2) == 0 and not (g < 256 and self.det(g)):
                all_bad.add(g)
        need(len(all_bad) == 3915, "wrong BAD cardinal")
        remain, rep = set(all_bad), []
        while remain:
            r = min(remain)
            rep.append(r)
            orbit = {self.mul(self.mul(g,r),self.inv(g)) for g in range(self.n)}
            need(orbit <= remain, "bad orbit partition mismatch")
            remain -= orbit
        need(len(rep) == 21, "wrong representative count")
        return rep


def vinv(w):
    return tuple(-i for i in reversed(w))


def check(path):
    h, gen, coc, sig, phi = load(path)
    q = Crown(h,gen)
    need(all(coc[0][i] == coc[i][0] == 0 for i in range(8)), "cocycle normalization")
    need(all(coc[a][b] ^ coc[a^b][c] == coc[b][c] ^ coc[a][b^c]
             for a in range(8) for b in range(8) for c in range(8)), "cocycle identity")
    # The exported layout encodes the ascending normal form as a bit set.
    need(all(coc[a][1<<j] == 0 for j in range(3) for a in range(1<<j)),
         "low-bit normal form incompatible")

    def kmul(x,y):
        return x ^ y ^ (coc[x&7][y&7] << 3)

    def kinv(x):
        u = x & 7
        return x ^ (coc[u][u] << 3)

    need(all(row[0] == 1<<i for i,row in enumerate(phi)), "root coordinates")
    need(all(x&7 == 0 for row in phi[3:] for x in row), "central images are not central")
    lows = [[0]*q.n]
    for a in range(1,8):
        i = a.bit_length()-1
        lows.append([kmul(v,y) for v,y in zip(lows[a^(1<<i)],phi[i])])

    def image_at(k,v):
        r = lows[k&7][v]
        mask = k >> 3
        while mask:
            low = mask & -mask
            r ^= phi[2+low.bit_length()][v]
            mask ^= low
        return r

    for a in range(8):
        for b in range(8):
            x = lows[a]; y = lows[b]; z = lows[a^b]
            for v in range(q.n):
                want = z[v] ^ image_at(coc[a][b] << 3,v)
                need(kmul(x[v],y[v]) == want, f"basis image law {a} {b} {v}")
    print("PASS all local basis image homomorphisms")

    def wmul(a,b):
        p,f = a
        r,g = b
        return (q.mul(p,r), [kmul(f[i],y) for i,y in zip(q.shift(r),g)])

    def winv(a):
        p,f = a
        r = q.inv(p)
        return r,[kinv(f[i]) for i in q.shift(r)]

    def fourth(a):
        s = wmul(a,a)
        return wmul(s,s)

    def ident(a):
        return a[0] == 0 and not any(a[1])

    L = list(zip(gen,sig))
    I = (0,[0]*q.n)
    Li = list(map(winv,L))
    for s,f in L:
        shift = q.shift(s)
        vi = q.inv(s)
        for b, tab in enumerate(phi):
            k = kmul(kmul(f[vi],tab[vi]),kinv(f[vi]))
            for v,j in enumerate(shift):
                need(kmul(f[v],tab[v]) == kmul(image_at(k,j),f[v]),
                     f"non-normalizing generator {s} {b} {v}")
    print("PASS all normalization checks")

    def word(w):
        r = I
        for a in w:
            r = wmul(r,L[a-1] if a>0 else Li[-a-1])
        return r

    def wkey(w):
        r = 0
        for a in w:
            r = q.mul(r,gen[a-1] if a>0 else q.inv(gen[-a-1]))
        return r
    levels=((),(1,),(2,),(-2,),(1,2),(1,-2),(2,2),(1,2,2))
    V=[w+(3,)+vinv(w) for w in levels]
    S={0:()}
    for v in V:
        S.update({i ^ wkey(v): t+v for i,t in S.copy().items()})
    need(len(S)==256,"translation basis does not span")
    rels=[(1,)*3,(2,)*5,(1,-2,1,-2),(3,3)]
    rels += [vinv(a)+vinv(b)+a+b for i,a in enumerate(V) for b in V[i+1:]]
    for a in (1,2):
        for w in V:
            z=(a,)+w+(-a,)
            rels.append(z+vinv(S[wkey(z)]))
    need(len(rels)==48,"presentation length")
    for i,w in enumerate(rels):
        p, r = word(w)
        need(p == 0 and all(x == image_at(r[0],v) for v,x in enumerate(r)),
             f"quotient relator {i}")
    print("PASS all 48 quotient relator memberships")

    # From the already checked presentation, the kernel of the marked
    # subgroup is contained in phi(K0). At the identity coordinate its
    # Schreier elements can be computed without forming their full arrays.
    # Normal forms modulo the squares and commutators are binary vectors.
    frattini = {}
    def insert(piv, v):
        while v:
            j = v.bit_length()-1
            if j not in piv:
                piv[j] = v
                return
            v ^= piv[j]

    def reduce(piv,v):
        while v:
            j = v.bit_length()-1
            if j not in piv:
                return v
            v ^= piv[j]
        return 0

    for i in (1,2,4):
        insert(frattini,coc[i][i]<<3)
        for j in (1,2,4):
            insert(frattini,(coc[i][j]^coc[j][i])<<3)
    need(all(reduce(frattini,s<<3)==0 for line in coc for s in line),
         "packet coordinates do not linearize modulo squares and commutators")
    lifts = dict(zip((1,2,3,-1,-2,-3), L+Li))
    def root(w):
        v,r = 0,0
        for a in reversed(w):
            g,f = lifts[a]
            r = kmul(f[v],r)
            v = q.mul(g,v)
        need(v == 0, "not a Schreier word")
        return r

    generated = frattini.copy()
    for g,w in q.words.items():
        for i,pmark in enumerate(gen,1):
            u = q.mul(g,pmark)
            insert(generated,root(w+(i,)+vinv(q.words[u])))
    need(len(generated) == 38, "Schreier generator image does not span K0/Frattini")
    print(f"PASS all 46080 root Schreier labels span modulo Frattini (rank {len(frattini)})")

    reps=q.bad_reps()
    for r in reps:
        t = word(q.words[r])
        need(t[0] == r and ident(fourth(t)), f"base fourth power {r}")
        for i,b in enumerate(phi):
            x = (0,b)
            need(ident(fourth(wmul(x,t))),f"single fourth power {r} {i}")
            if i<3:
                for j,c in enumerate(phi[:3]):
                    need(ident(fourth(wmul(x,wmul((0,c),t)))),
                         f"ordered mixed fourth power {r} {i} {j}")
    print("PASS all 21 BAD reps, 38 direct single tests and 9 mixed tests each")
    x4 = fourth(L[2])
    need(not ident(x4) and ident(wmul(x4,x4)), "no order-8 witness")
    print("PASS marked order eight")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("export")
    check(p.parse_args().export)
