from itertools import product
# Central product D8 * C8: a,b involutions, [a,b]=c^4, c central of order 8.
K=list(product(range(2),range(2),range(8)))
e=(0,0,0)
def mul(x,y):
    i,j,k=x; u,v,w=y
    return (i^u,j^v,(k+w+4*j*u)%8)
def pw(x,n):
    r=e
    for _ in range(n): r=mul(r,x)
    return r
def inv(x): return pw(x,7)
def comm(x,y): return mul(mul(mul(inv(x),inv(y)),x),y)
def subgroup(xs):
    xs=set(xs); s={e}; todo=[e]
    while todo:
        x=todo.pop()
        for y in xs:
            z=mul(x,y)
            if z not in s: s.add(z); todo.append(z)
    return s
assert all(mul(mul(x,y),z)==mul(x,mul(y,z)) for x,y,z in product(K,repeat=3))
assert all(pw(x,8)==e for x in K)
K2=subgroup(pw(x,2) for x in K); K4=subgroup(pw(x,4) for x in K)
D=subgroup(comm(x,y) for x,y in product(K,repeat=2)); O=subgroup(x for x in K if pw(x,2)==e)
assert D==K4=={e,(0,0,4)}
assert all(comm(x,y)==e for x in K2 for y in K)
assert all(pw(mul(x,y),4)==mul(pw(x,4),pw(y,4)) for x,y in product(K,repeat=2))
assert (0,0,2) in O and pw((0,0,2),2)!=e
assert subgroup(comm(x,y) for x,y in product(O,repeat=2))==D
assert len(K)//len(K2)==8
print(f'K={len(K)}, K^2={len(K2)}, K^4={len(K4)}, Omega_1(K)={len(O)}, Omega_1(K) exponent 4; all checks passed')
