"""Exact regression for central-commutator fourth-power descent.
The examples do NOT have a full SL2 crown quotient. They test the local
collection, homomorphism and coprime-action step, not the global theorem.
"""
from itertools import product
import sys

D = list(product(range(4), range(2)))
I = (0, 0)
R = (1, 0)

def mul_pair(a, b, q8=False):
    i,j=a; u,v=b
    return ((i + (-1 if j else 1)*u + (2*j*v if q8 else 0)) % 4, j^v)

def alpha_pair(a):
    i,j=a
    return ((i+j)%4,j)

def beta_q8(a):
    i,j=a
    out=I
    for _ in range(i): out=mul_pair(out,(0,1),True)
    if j: out=mul_pair(out,(1,1),True)
    return out

def check_case(qflags, beta_raw, quotient_diagonal=False):
    n=len(qflags); identity=(I,)*n
    z=tuple(R if not q else I for q in qflags)
    def canon(k):
        if quotient_diagonal and k[0][0]>=2:
            return tuple(((a+2)%4,b) for a,b in k)
        return k
    def mul(k,l):
        return canon(tuple(mul_pair(a,b,q) for a,b,q in zip(k,l,qflags)))
    def alpha(k):
        return canon(tuple(a if q else alpha_pair(a) for a,q in zip(k,qflags)))
    def beta(k): return canon(beta_raw(k))
    z=canon(z)
    S=sorted({canon(k) for k in product(D, repeat=n)})
    def pw(k,m):
        out=identity
        for _ in range(m):out=mul(out,k)
        return out
    def inv(k):return pw(k,3)
    def comm(k,l):return mul(mul(mul(k,l),inv(k)),inv(l))
    def ext_mul(a,b):
        k,e=a;l,f=b
        out=mul(k,alpha(l) if e else l)
        if e and f:out=mul(out,z)
        return out,e^f
    def fourth(k):
        u=ext_mul((k,1),(k,1)); v=ext_mul(u,u)
        assert v[1]==0
        return v[0]
    x4=fourth(identity)
    def defect(k):return mul(fourth(k),inv(x4))
    C={comm(k,l) for k,l in product(S,repeat=2)}
    # In these concrete groups all elements of C are single commutators.
    assert all(mul(c,d) in C for c,d in product(C,repeat=2))
    assert all(alpha(c)==c and pw(c,2)==identity for c in C)
    assert all(mul(c,k)==mul(k,c) for c,k in product(C,S))
    assert alpha(z)==z and beta(z)==z
    for k in S:
        assert pw(k,4)==identity
        assert alpha(alpha(k))==mul(mul(z,k),inv(z))
        assert beta(beta(beta(k)))==k and alpha(beta(k))==beta(alpha(k))
        formula=mul(mul(pw(k,2),alpha(pw(k,2))),comm(alpha(k),k))
        assert defect(k)==formula and defect(k) in C
        assert defect(beta(k))==beta(defect(k))
    for k,l in product(S,repeat=2):
        assert alpha(mul(k,l))==mul(alpha(k),alpha(l))
        assert beta(mul(k,l))==mul(beta(k),beta(l))
        assert defect(mul(k,l))==mul(defect(k),defect(l))
    central_c=all(beta(c)==c for c in C)
    if central_c:
        fixed={defect(k) for k in S if beta(k)==k}
        assert fixed=={defect(k) for k in S}
        assert all(defect(commut)==identity for commut in (mul(inv(k),beta(k)) for k in S))
    else:
        assert all(beta(c)!=c for c in C if c!=identity)
        assert any(defect(k)!=identity for k in S)
        assert all(defect(k)==identity for k in S if beta(k)==k)
    print(f'S={len(S)} C={len(C)} pair checks={len(S)**2} odd action trivial on C={central_c} defect image={len({defect(k) for k in S})}')

if __name__=='__main__':
    print(sys.version.split()[0])
    check_case((False,True), lambda k:(k[0],beta_q8(k[1])))
    check_case((False,False,False),lambda k:(k[2],k[0],k[1]),True)
