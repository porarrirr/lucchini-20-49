"""Exact voltage certificate for M_2(F2) semidirect SL_2(F2)."""
from itertools import product

LABELS = ('000120223031133203000030221003000020222110131003000331223013110000001020001000211001222112110001000031030133203203310001003000032230031020003310020213001102000201131230221220200001001002200333130230011003003133000000312130303031211003200000130001000011002313000001133133301000001000000000')

def det(x):
    a,b,c,d=x
    return (a*d+b*c)%2

def mm(x,y):
    return tuple(sum(x[2*i+k]*y[2*k+j] for k in range(2))%2 for i in range(2) for j in range(2))

I=(1,0,0,1)
H=[I]+[x for x in product(range(2),repeat=4) if x!=I and det(x)==1]
# W is encoded column-major: (a,c,b,d).
W=[tuple((i>>j)&1 for j in (0,2,1,3)) for i in range(16)]
Q=[(h,w) for h in H for w in W]
index={q:i for i,q in enumerate(Q)}

def mul(x,y):
    h,w=Q[x]; k,v=Q[y]
    return index[mm(h,k),tuple(a^b for a,b in zip(w,mm(h,v)))]

def bad(x):
    h,w=Q[x]
    return h!=I or not det(w)

def verify():
    labels=list(map(int,LABELS)); n=len(Q)
    gs=[index[(0,1,1,0),W[0]],index[(0,1,1,1),W[0]],index[I,I]]
    assert n==96 and len(labels)==3*n and set(labels)<=set(range(4))
    seen={0}; todo=[0]
    for x in todo:
        for g in gs:
            y=mul(x,g)
            if y not in seen: seen.add(y); todo.append(y)
    assert len(seen)==n
    # Verify every BAD cyclic subgroup's weighted voltage is a coboundary.
    cyclic=set()
    for x in range(1,n):
        x2=mul(x,x)
        if bad(x) and mul(x2,x2)==0:
            cyclic.add(tuple(sorted({0,x,x2,mul(x,x2)})))
    checks=0
    for C in sorted(cyclic):
        cosets=sorted({tuple(sorted(mul(c,x) for c in C)) for x in range(n)})
        cid={x:i for i,c in enumerate(cosets) for x in c}
        assert len(cid)==n
        adj=[[] for _ in cosets]
        for i,c in enumerate(cosets):
            for j,g in enumerate(gs):
                ys={cid[mul(x,g)] for x in c}
                assert len(ys)==1
                v=ys.pop()
                a=((4//len(C))*sum(labels[3*x+j] for x in c))%4
                adj[i].append((v,a))
        pot={cid[0]:0}; todo=[cid[0]]
        for u in todo:
            for v,a in adj[u]:
                val=(pot[u]+a)%4
                if v not in pot: pot[v]=val;todo.append(v)
                assert pot[v]==val
                checks+=1
        assert len(pot)==len(cosets)
    z=gs[2]; assert mul(z,z)==0 and not bad(z)
    assert (2*(labels[2]+labels[3*z+2]))%4==2
    print(f'PASS: {n} quotient elements, {len(cyclic)} BAD cyclic subgroups, {checks} weighted edges, target voltage 2 mod 4')

if __name__=='__main__': verify()
