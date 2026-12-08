"""Exact GF(4) certificate for the degree-five/eight norm identities."""
from itertools import product

M = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
I = (1,0,0,1)
WORDS = list(product(range(4), repeat=5))
MONS = [(a,b,c,8-a-b-c) for a in range(9) for b in range(9-a)
        for c in range(9-a-b)]

def prod(xs):
    z = 1
    for x in xs:
        z = M[z][x]
    return z

def act(n,w):
    a,b,c,d = n
    e,f,g,h = w
    return (M[a][e]^M[b][g], M[a][f]^M[b][h],
            M[c][e]^M[d][g], M[c][f]^M[d][h])

def pure8(w):
    return [prod(x for x,k in zip(w,mon) for _ in range(k)) for mon in MONS]

def row(w,n):
    u = act(n,w)
    out = []
    for word in WORDS:
        z = 0
        for i in range(4):
            z ^= prod((w if i <= j < i+2 else u)[k]
                      for j,k in enumerate(word))
        out.append(z)
    return out + pure8(w)

def pack(v):
    return (sum((x&1)<<i for i,x in enumerate(v)),
            sum((x>>1)<<i for i,x in enumerate(v)))

def scale(v,f):
    a,b = v
    return ((0,0),(a,b),(b,a^b),(a^b,a))[f]

def xor(v,w):
    return (v[0]^w[0],v[1]^w[1])

def lead(v):
    i = (v[0]|v[1]).bit_length()-1
    return i, ((v[0]>>i)&1)|(((v[1]>>i)&1)<<1)

def reduce(v,c,basis):
    while v[0]|v[1]:
        i,f = lead(v)
        if i not in basis:
            break
        w,d = basis[i]
        v,c = xor(v,scale(w,f)),xor(c,scale(d,f))
    return v,c

def main():
    points = list(product(range(4),repeat=4))
    ws = [w for w in points if any(w) and next(x for x in w if x)==1]
    ns = [n for n in ws if act(n,n)==(0,0,0,0)]
    assert len(ws)==85 and len(ns)==5 and len(MONS)==165
    pairs = list(product(ws,ns))
    target = [0]*len(WORDS)+pure8(I)
    basis = {}
    for j,(w,n) in enumerate(pairs):
        v,c = reduce(pack(row(w,n)),(1<<j,0),basis)
        if v[0]|v[1]:
            i,f = lead(v)
            inv = (0,1,3,2)[f]
            basis[i] = scale(v,inv),scale(c,inv)
        v,c = reduce(pack(target),(0,0),basis)
        if not (v[0]|v[1]):
            break
    else:
        raise AssertionError('target not in span')
    cert = [(i,((c[0]>>i)&1)|(((c[1]>>i)&1)<<1))
            for i in range(len(pairs)) if ((c[0]|c[1])>>i)&1]
    # Verify with plain field arithmetic, independently of bit-plane elimination.
    check = [0]*len(target)
    for i,f in cert:
        check = [a^M[f][b] for a,b in zip(check,row(*pairs[i]))]
    assert check==target
    print(f'{len(pairs)} candidate rows; {j+1} processed; rank {len(basis)}')
    print(f'Verified {len(cert)} terms in {len(target)} GF(4) coordinates.')
    for i,f in cert:
        print(f,pairs[i][0],pairs[i][1])

if __name__=='__main__':
    main()
