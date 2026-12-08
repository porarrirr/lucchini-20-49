"""Replay an order-2 central subgroup of the rank-20 normal-core candidate.

Run only after the same dual's orbit and full normal-core replay pass.
The checked output is a subgroup avoiding the marked fourth power,
not a new implementation of the underlying normal-core verifier.
"""
import sys
from functools import lru_cache
from check_crown_dual_core import data
from check_crown_central_dual import Dual
from crown_word_lift import Crown
from verify_crown_dual_extension import Algebra, bits, signed_chords

g, f = Crown(), Dual(sys.argv[1])
with open(sys.argv[2]) as stream:
    orbit = [int(k) for k in stream]
assert len(set(orbit)) == len(orbit) == 20 and orbit[0] == g.e
chord, _, words = data(g, f)
d, n = f.d, len(orbit)
alg = Algebra(f)
alg.mask = lru_cache(maxsize=None)(alg.mask)
def ev(h,w):
    return f.evaluate(signed_chords(g,chord,g.idx[h],w))

def xor(xs):
    z = 0
    for y in xs:
        z ^= y
    return z

base = [[ev(h,w) for w in words] for h in orbit]
assert all(v == 1<<i for i,(v,_) in enumerate(base[0]))
conj = [[[ev(h,(a,)+w+(-a,)) for w in words] for h in orbit] for a in (1,2,3)]

def comm_cols(bas,i,j):
    return sum(alg.comm(row[i][0],row[j][0])<<k for k,row in enumerate(bas))

def insert(piv,v,c=0):
    while v:
        j=v.bit_length()-1
        if j not in piv:
            piv[j]=(v,c)
            return True
        r,s=piv[j]; v^=r; c^=s
    return False

def reduce(piv,v):
    t=0
    while v:
        j=v.bit_length()-1
        if j not in piv:
            return v,t
        w,s=piv[j]; v^=w;t^=s
    return 0,t

constraint = {}
comm = {}
comm_words=[]
for i in range(d):
    pol_i = [comm_cols(base,i,j) for j in range(d)]
    for k in range(n):
        insert(constraint,sum(((z>>k)&1)<<j for j,z in enumerate(pol_i)))
    for j,z in enumerate(pol_i[:i]):
        if insert(comm,z,1<<len(comm_words)):
            comm_words.append((i,j))
assert len(comm) == n
rad_dim=d-len(constraint)
def nullspace(pivots, dim):
    result=[]
    for i in range(dim):
        if i in pivots: continue
        v=1<<i
        for j,(row,_) in sorted(pivots.items()):
            if (v&row).bit_count()%2:
                v ^=1<<j
        assert all(not ((v&r).bit_count()%2) for r,_ in pivots.values())
        result.append(v)
    return result

def product(row, v):
    x=(0,0)
    for i in bits(v):
        x=alg.mul(x,row[i])
    return x

rad_first = nullspace(constraint,d)
sq_constraints={}
for row in base:
    p = [product(row,v) for v in rad_first]
    row_bits = sum(alg.mul(w,w)[1]<<i for i,w in enumerate(p))
    insert(sq_constraints,row_bits)
rad_basis = [xor(rad_first[i] for i in bits(v))
             for v in nullspace(sq_constraints,len(rad_first))]
print("radical",rad_dim,"radical with zero squares",len(rad_basis),flush=True)

rad = [[product(row,v) for v in rad_basis] for row in base]
assert all(alg.mul(x,x) == (0,0) for row in rad for x in row)
basis_space={}
for i,v in enumerate(rad_basis):
    assert insert(basis_space,v,1<<i)
def vector_image(a,v):
    lhs = [product(row,v) for row in conj[a]]
    p=lhs[0][0]
    rem,u=reduce(basis_space,p)
    assert rem == 0
    rhs = [product(row,u) for row in rad]
    assert all(x[0]==y[0] for x,y in zip(lhs,rhs))
    z=sum((x[1]^y[1])<<k for k,(x,y) in enumerate(zip(lhs,rhs)))
    return (u<<n)|z

acts=[]
for a in range(3):
    cols=[]
    ci=[comm_cols(conj[a],i,j) for i,j in comm_words]
    for k in range(n):
        r,c=reduce(comm,1<<k)
        assert r == 0
        cols.append(xor(ci[i] for i in bits(c)))
    for v in rad_basis:
        cols.append(vector_image(a,v))
    assert all(cols) and len(cols)==n+len(rad_basis)
    verify={}
    assert all(insert(verify,c) for c in cols)
    acts.append(cols)
target_labels = [ev(h,(1,)*4) for h in orbit]
assert all(v == 0 for v,_ in target_labels)
target = sum(z<<k for k,(_,z) in enumerate(target_labels))
assert target &1
print(f"centre elementary module dimension {len(acts[0])}, target {target}",flush=True)


def apply(cols, v):
    return xor(cols[i] for i in bits(v))


# Solve for the simultaneous fixed vectors under the three marks.
dim = n + len(rad_basis)
fixed_rows = {}
for cols in acts:
    for i in range(dim):
        insert(fixed_rows, sum((((u >> i) & 1) ^ (k == i)) << k
                               for k, u in enumerate(cols)))
invariants = nullspace(fixed_rows, dim)
assert all(apply(cols, target) == target for cols in acts)
assert len(invariants) == 24
extension = {}
assert insert(extension, target)
keep = [v for v in invariants if insert(extension, v)]
assert len(keep) == 23

# Check pointwise centrality, rank and non-membership from the chosen vectors.
subspace = {}
for v in keep:
    assert all(apply(cols, v) == v for cols in acts)
    assert insert(subspace, v)
assert reduce(subspace, target)[0] != 0
print("PASS central quotient: fixed dimension 24, removed rank 23, marked fourth power survives")
