"""Exact F2 bitset elimination in two truncated tensor algebras, degrees 1..4.
Only necessary fourth-power relations are imposed; a negative result excludes
all associative algebra quotients of these particular algebras as LC examples.
"""
from itertools import product
import argparse
from time import perf_counter
import platform

parser = argparse.ArgumentParser()
parser.add_argument("--nonsplit", action="store_true")
args = parser.parse_args()
N = 9 if args.nonsplit else 8
SIZE = [0] + [N**i for i in range(1,5)]
OFFSET = [sum(SIZE[:i]) for i in range(5)]
DIM = sum(SIZE)
DEG = [0] * DIM
for d in range(1, 5):
    DEG[OFFSET[d]:OFFSET[d] + SIZE[d]] = [d] * SIZE[d]
MASK = [0] + [(1 << n)-1 for n in SIZE[1:]]


def bits(x):
    while x:
        v = x & -x
        yield v.bit_length()-1
        x ^= v


def homogeneous(x, d):
    return (x >> OFFSET[d]) & MASK[d]


def mul(x, y):
    out = 0
    for i in bits(x & ((1 << OFFSET[4])-1)):
        d = DEG[i]
        a = i - OFFSET[d]
        for e in range(1, 5-d):
            out ^= homogeneous(y, e) << (OFFSET[d+e] + a*SIZE[e])
    return out


def square(x):
    return mul(x, x)


def fourth(x):
    return square(square(x))


def sym(x, y):
    return mul(x,y) ^ mul(y,x)


def left(x,g):
    out = 0
    for d in range(1,4):
        out ^= homogeneous(x,d) << (OFFSET[d+1] + g*SIZE[d])
    return out


def right(x,g):
    out = 0
    for d in range(1,4):
        for a in bits(homogeneous(x,d)):
            out ^= 1 << (OFFSET[d+1]+a*N+g)
    return out


def f4mul(x,y):
    z=0
    while y:
        if y&1: z ^= x
        y >>= 1; x <<= 1
        if x&4: x ^= 7
    return z


def det(u,v):
    return f4mul(u[0],v[1]) ^ f4mul(u[1],v[0])


def act(h,v):
    a,b,c,d=h
    return (f4mul(a,v[0]) ^ f4mul(b,v[1]), f4mul(c,v[0]) ^ f4mul(d,v[1]))


def mm(h,j):
    a,c=act(h,(j[0],j[2])); b,d=act(h,(j[1],j[3]))
    return a,b,c,d


def unpack(w):
    return tuple((w >> (2*i)) & 3 for i in range(4))


def pack(v):
    return sum(x << (2*i) for i,x in enumerate(v))


def actw(h,w):
    v=unpack(w)
    hv=act(h,v[:2])+act(h,v[2:])
    if N == 8: return pack(hv)
    q=f4mul(v[0],v[1]) ^ f4mul(hv[0],hv[1])
    tr=q ^ f4mul(q,q)
    return pack(hv) | (((w>>8)^tr)<<8)


def is_deficient(w):
    v=unpack(w)
    return det(v[:2],v[2:]) == 0


class Ideal:
    def __init__(self):
        self.basis = [0]*DIM
        self.queue = []
        self.rank = 0
    def reduce(self, x):
        # lowest-degree pivot
        while x:
            p=(x & -x).bit_length()-1
            r=self.basis[p]
            if not r: break
            x ^= r
        return x
    def add(self,x):
        x=self.reduce(x)
        if not x: return False
        p=(x & -x).bit_length()-1
        self.basis[p]=x
        self.rank += 1
        if p<OFFSET[4]: self.queue.append(x)
        return True
    def close(self):
        while self.queue:
            x=self.queue.pop()
            for g in range(N):
                self.add(left(x,g)); self.add(right(x,g))


def main():
    T=perf_counter()
    H=[h for h in product(range(4), repeat=4) if det((h[0],h[2]),(h[1],h[3]))==1]
    I=(1,0,0,1)
    invol=[h for h in H if h!=I and mm(h,h)==I]
    assert len(invol)==15
    ideal=Ideal()
    def report(label):
        ideal.close()
        surviving = sum(bool(ideal.reduce(fourth(w))) for w in range(1<<N) if not is_deficient(w))
        survives = bool(surviving)
        print(f'{label}: rank {ideal.rank}/{DIM}, full-rank surviving lifts={surviving}, {perf_counter()-T:.3f}s',flush=True)
        return survives
    print(f'Python {platform.python_version()}, free algebra dimension {DIM}',flush=True)
    for w in range(1<<N):
        if is_deficient(w): ideal.add(fourth(w))
    if not report('Rank-deficient fourth powers'): return
    for h in invol:
        for w in range(1<<N):
            hw=actw(h,w)
            ideal.add(square(w ^ hw ^ mul(w,hw)))
    if not report('All involution fourth-power relations for linear lifts'): return
    raise SystemExit("The necessary relations did not kill all maximal witnesses.")

if __name__=='__main__': main()
