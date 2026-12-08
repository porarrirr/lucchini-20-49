"""Check sharpness of the abstract isolated-grid lemma, not a crown example."""
from itertools import product
import sys

def mul(A,B,p):
    d=len(A)
    return [[sum(A[i][k]*B[k][j] for k in range(i,j+1))%p if i<=j else 0 for j in range(d)] for i in range(d)]

def eye(d):
    return [[int(i==j) for j in range(d)] for i in range(d)]

def power(A,n,p):
    R=eye(len(A))
    while n:
        if n&1: R=mul(R,A,p)
        A=mul(A,A,p); n//=2
    return R

def check(p,t,e,weighted=False):
    N=t+(p-1)*e
    m=1
    while m<N: m*=p
    assert m==N
    d=N+1+weighted
    vertices=[0]+list(range(1+weighted,d))
    assert len(vertices)==N+1
    assert not weighted or t>=2
    X=[eye(d) for _ in range(t)]; Y=[eye(d) for _ in range(e)]
    for i in range(t): X[i][vertices[i]][vertices[i+1]]=1
    k=t
    for j in range(e):
        for c in range(1,p):
            X[int(weighted)][vertices[k]][vertices[k+1]]=1
            Y[j][vertices[k]][vertices[k+1]]=(-c)%p
            k+=1
    XP=[[power(A,i,p) for i in range(2)] for A in X]
    YP=[[power(A,i,p) for i in range(p)] for A in Y]
    I=eye(d); witness=eye(d); witness[0][-1]=1
    count=0
    for ns in product(range(2),repeat=t):
        for hs in product(range(p),repeat=e):
            A=eye(d)
            for i,n in enumerate(ns): A=mul(A,XP[i][n],p)
            for j,h in enumerate(hs): A=mul(A,YP[j][h],p)
            actual=power(A,m,p)
            expected=witness if all(ns) and not any(hs) else I
            assert actual==expected,(p,t,e,ns,hs)
            count+=1
    print(f'p={p}, t={t}, e={e}, class={N+weighted}, weighted={weighted}, grid={count}, nontrivial=1')

if __name__=='__main__':
    print(sys.version.split()[0])
    for params in [(2,2,2),(3,1,1),(3,3,3),(3,5,2),(5,1,1)]: check(*params)
    for params in [(2,2,2),(3,3,3),(3,5,2)]: check(*params,weighted=True)
