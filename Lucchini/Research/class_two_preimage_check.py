from itertools import product


def check(m):
    # Class-two group (Z/m)^4 x Z/m with bilinear central cocycle.
    def B(a, b):
        return a[0]*b[3] + a[1]*b[2]

    def mul(x, y):
        a, z = x
        b, w = y
        return tuple((i+j)%m for i,j in zip(a,b)), (z+w+B(a,b))%m

    def power(x, n):
        a,z=x
        return tuple(n*i%m for i in a), (n*z+n*(n-1)//2*B(a,a))%m

    e=((0,)*4,0)
    # K is the Frattini subgroup: all even vectors and all central coordinates.
    def inK(x):
        return all(i%2 == 0 for i in x[0])

    def inN(x):
        a,z=x
        # Centralizes K iff 2*a=0; require order dividing 2.
        return inK(x) and all(2*i%m == 0 for i in a) and power(x,2)==e

    kgen=[(tuple(2 if j==i else 0 for j in range(4)),0) for i in range(4)] + [((0,)*4,1)]
    bad=good=0
    for a in product(range(m),repeat=4):
        det=B(a,a)%2
        for z in range(m):
            x=a,z
            # Check the formula against repeated multiplication at m=4,8.
            y=e
            for _ in range(m): y=mul(y,x)
            assert y==power(x,m)==((0,)*4,(m//2)*det)
            assert power(x,2*m)==e
            if det:
                good+=1
                assert power(x,m)!=e and inN(power(x,m))
                assert not inN(power(x,m//2))
            else:
                bad+=1
                assert power(x,m)==e
                if m>=8: assert inN(power(x,m//2))
            for k in kgen:
                assert power(mul(k,x),m)==power(x,m)
    # Explicitly show K need not be abelian before the descent.
    u,v=kgen[0],kgen[3]
    assert (mul(u,v)==mul(v,u))==(m==4)
    print(f'm={m}: |P|={m**5}, bad={bad}, good={good}, K nonabelian={m>4}; all checks passed')


if __name__=='__main__':
    for m in (4,8): check(m)
