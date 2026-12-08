"""Exact binary linear controls for the class-three short-lift tensor argument.
No GAP search and no construction of a selective extension is claimed.
"""
from itertools import combinations, product


def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 4:
            a ^= 7  # X^2+X+1
    return c


def mm(g, h):
    a,b,c,d = g
    e,f,i,j = h
    return (mul(a,e)^mul(b,i), mul(a,f)^mul(b,j),
            mul(c,e)^mul(d,i), mul(c,f)^mul(d,j))


I = (1,0,0,1)
H = [g for g in product(range(4), repeat=4)
     if mul(g[0],g[3]) ^ mul(g[1],g[2]) == 1]


def order(g):
    a, n = I, 0
    while True:
        a, n = mm(a, g), n+1
        if a == I:
            return n


s = (1,1,0,1)
t = next(g for g in H if order(g) == 3 and order(mm(s,g)) == 5)


def act(g, w):
    a,b,c,d = g
    x,y = w & 3, w >> 2
    return (mul(a,x)^mul(b,y)) | ((mul(c,x)^mul(d,y)) << 2)


def pull(row, g):
    return sum(((row & act(g, 1 << i)).bit_count() % 2) << i for i in range(4))


def cocycle(r, z):
    # r_g is the top row of the triangular representation; right product g*h.
    out = {I: 0}
    stack = [I]
    for g in stack:
        for h, row in [(s,r),(t,z)]:
            gh = mm(g,h)
            rh = row ^ pull(out[g],h)
            if gh in out:
                if out[gh] != rh:
                    return None
            else:
                out[gh] = rh
                stack.append(gh)
    assert len(out) == len(H) == 60
    return out


def representatives():
    cs = {(r,z): c for r,z in product(range(16), repeat=2)
          if (c := cocycle(r,z)) is not None}
    cob = {(l ^ pull(l,s), l ^ pull(l,t)) for l in range(16)}
    pending = set(cs)
    reps = []
    while pending:
        r,z = min(pending)
        orbit = {(r^a,z^b) for a,b in cob}
        assert orbit <= set(cs)
        pending -= orbit
        reps.append(cs[r,z])
    print('natural cocycles:',len(cs),'coboundaries:',len(cob),'classes:',len(reps))
    return reps


def det(w):
    x,y = w & 15, w >> 4 & 15
    return mul(x & 3,y >> 2) ^ mul(x >> 2,y & 3)


def polar(u,v):
    u,v = u & 255, v & 255
    return det(u^v)^det(u)^det(v)


class Basis:
    def __init__(self):
        self.rows = {}
    def add(self, row):
        while row:
            i = row.bit_length()-1
            if i in self.rows:
                row ^= self.rows[i]
            else:
                self.rows[i] = row
                return
    def has(self, row):
        while row:
            i = row.bit_length()-1
            if i not in self.rows:
                return False
            row ^= self.rows[i]
        return True


class Tensor:
    def __init__(self,n):
        self.n=n
        self.idx={}
        for i,j in combinations(range(n),2):
            for k in range(n):
                self.idx[i,j,k]=len(self.idx)+2  # first two bits = determinant functional
        self.b=Basis()
        for i,j,k in combinations(range(n),3):
            self.b.add(self.e(i,j,k)^self.e(j,k,i)^self.e(k,i,j))
    def e(self,i,j,k):
        return 0 if i==j else 1<<self.idx[min(i,j),max(i,j),k]
    def short(self,u):
        # T(u,v,u) = ell(polar(u,v)), all v in a binary basis.
        supp=[i for i in range(self.n) if u>>i&1]
        for j in range(self.n):
            row=polar(u,1<<j)
            for i,k in product(supp,repeat=2):
                row ^= self.e(i,j,k)
            self.b.add(row)
    def report(self):
        return len(self.b.rows),tuple(self.b.has(x) for x in [1,2,3])


def affine_short_set(h, c1, c2, z):
    result=set()
    for w in range(256):
        a,b=w&15,w>>4
        norm=(a^act(h,a))|((b^act(h,b))<<4)
        top=((c1[h]&a).bit_count()+(c2[h]&b).bit_count())%2
        result.add(norm|((top^z)<<8))
    assert len(result)==16  # rank(N) <=4 since N^2=0 on dimension 9, >=4 on W
    assert all(det(u)==0 for u in result)
    return result


def main():
    inv=[g for g in H if order(g)==2]
    assert len(inv)==15
    base=Tensor(8)
    for w in range(256):
        if det(w)==0:
            base.short(w)
    print('linear short section:',base.report())
    assert base.report()[1][:2]==(True,True)
    reps=representatives()
    results={}
    for i,j in product(range(len(reps)),repeat=2):
        for z in (0,1):
            short=set().union(*(affine_short_set(h,reps[i],reps[j],z) for h in inv))
            ten=Tensor(9)
            for u in short:
                ten.short(u)
            result=(len(short),*ten.report())
            results.setdefault(result,[]).append((i,j,z))
    print('one-dimensional kernel cases:',sum(map(len,results.values())))
    for result,params in sorted(results.items()):
        print(result,params)


if __name__=='__main__':
    main()

# Complete test for arbitrary trivial H-module kernel, up to its cohomological
# support A0 (dimension <=4).  z outside A0 is a genuine tensor-level control.
def subspaces4():
    spaces={frozenset({0}): ()}
    for v in range(1,16):
        for span, basis in list(spaces.items()):
            if v not in span:
                ext=span|frozenset(w^v for w in span)
                spaces.setdefault(ext,basis+(v,))
    return sorted(spaces.values(),key=lambda b:(len(b),b))


def full_trivial_kernel():
    inv=[g for g in H if order(g)==2]
    reps=representatives()
    assert len(reps)==4 and all(v==0 for v in reps[0].values())
    # Choose a linear set of cohomology representatives, not arbitrary coset minima.
    c0,c1=reps[1:3]
    reps=[reps[0],c0,c1,{h:c0[h]^c1[h] for h in H}]
    rows={v:(reps[v&3],reps[v>>2]) for v in range(16)}
    totals={}
    surviving=[]
    for basis in subspaces4():
        r=len(basis)
        # all short sets, before translating by the common pure-square class z
        norms=set()
        for h in inv:
            local=set()
            for w in range(256):
                a,b=w&15,w>>4
                norm=(a^act(h,a))|((b^act(h,b))<<4)
                top=sum((((rows[v][0][h]&a).bit_count()+
                           (rows[v][1][h]&b).bit_count())%2)<<i
                        for i,v in enumerate(basis))
                local.add(norm|(top<<8))
            assert len(local)==16
            norms.update(local)
        for z in range(1<<r):
            ten=Tensor(8+r)
            for u in norms:
                ten.short(u^(z<<8))
            result=ten.report()
            excluded=result[1][:2]==(True,True)
            totals[r]=totals.get(r,0)+1
            if not excluded:
                surviving.append((basis,z,result))
    print('cohomological-support cases by dimension:',totals)
    print('surviving z-in-support cases:',surviving)
    return surviving


if __name__=='__main__':
    assert full_trivial_kernel()==[]
