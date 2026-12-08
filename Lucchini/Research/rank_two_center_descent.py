from itertools import product, combinations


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


def det(w):
    a,b,c,d = w
    return mul(a,d) ^ mul(b,c)


def add(w,v):
    return tuple(a^b for a,b in zip(w,v))


def pol(w,v):
    return det(add(w,v)) ^ det(w) ^ det(v)


def bits(w):
    return sum(a << (2*i) for i,a in enumerate(w))


def left(h,w):
    a,b,c,d=h; e,f,g,i=w
    return (mul(a,e)^mul(b,g),mul(a,f)^mul(b,i),mul(c,e)^mul(d,g),mul(c,f)^mul(d,i))


def reduce_row(row,piv):
    while row:
        k=row.bit_length()-1
        if k not in piv:
            break
        row ^= piv[k]
    return row


def insert(row,piv):
    row=reduce_row(row,piv)
    if row:
        piv[row.bit_length()-1]=row


def rank(rows):
    piv={}
    for row in rows:
        insert(row,piv)
    return len(piv)


W=list(product(range(4),repeat=4)); zero=(0,)*4
R=[w for w in W if w!=zero and det(w)==0]
H=[w for w in W if det(w)==1]
assert len(R)==75 and len(H)==60
for u in R:
    assert {pol(u,v) for v in R}==set(range(4))
for w in W:
    if det(w):
        assert rank(bits(left(h,w)) for h in H)==8
print('PASS: 75 rank-one pairing tests; 180 full-rank orbit spans')

# The local trilinear lemma: arbitrary involution in its binary Jordan form.
# Variables T(e_i,e_j,e_k), i<j; alternating first pair built in.
# Impose Jacobi, h-invariance, T(im N,im N,E)=0. Check that
# T(r,b,r)=0 for every r in im N and basis b by polarization.
for n,r in [(4,2),(6,2),(8,4),(10,4)]:
    pairs=list(combinations(range(n),2))
    ix={(i,j,k):p*n+k for p,(i,j) in enumerate(pairs) for k in range(n)}
    def t(i,j,k):
        return 0 if i==j else 1<<ix[min(i,j),max(i,j),k]
    def tv(a,b,c):
        out=0
        for i in a:
            for j in b:
                for k in c:
                    out^=t(i,j,k)
        return out
    h=[(i,i-r) if r<=i<2*r else (i,) for i in range(n)]
    piv={}
    for i,j,k in combinations(range(n),3):
        insert(t(i,j,k)^t(j,k,i)^t(k,i,j),piv)
    for i,j in pairs:
        for k in range(n):
            insert(tv(h[i],h[j],h[k])^t(i,j,k),piv)
    for i,j in combinations(range(r),2):
        for k in range(n):
            insert(t(i,j,k),piv)
    for mask in range(1,1<<r):
        a=[i for i in range(r) if mask>>i&1]
        for j in range(n):
            assert reduce_row(tv(a,[j],a),piv)==0
    print('PASS: local triple lemma',n,r,'rank',len(piv),'variables',len(ix))
