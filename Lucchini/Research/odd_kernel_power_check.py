from itertools import product
from collections import Counter

# K = extraspecial 2-group on F2^2 x F2^2 x F2.
def dot(x,y): return (x&y).bit_count()%2

def mul(a,b):
    x,y,z=a; u,v,w=b
    return x^u,y^v,z^w^dot(y,u)

def alpha(a):
    x,y,z=a
    return x^((x>>1)&1),y^((y&1)<<1),z

def beta(a):
    x,y,z=a
    return x^((y&1)<<1)^((y>>1)&1),y,z^((y&1)*((y>>1)&1))

def rot(a): return alpha(beta(a))

def act(l,a):
    i,j=l
    if j: a=alpha(a)
    for _ in range(i): a=rot(a)
    return a

def dmul(l,r):
    i,j=l; u,v=r
    return (i+(-1)**j*u)%4,j^v

def gmul(a,b):
    k,l=a; h,r=b
    return mul(k,act(l,h)),dmul(l,r)

K=list(product(range(4),range(4),range(2)))
L=list(product(range(4),range(2)))
G=list(product(K,L))
one=((0,0,0),(0,0))

def power(g,n):
    ans=one
    for _ in range(n): ans=gmul(ans,g)
    return ans

def image(g): i,j=g[1]; return i%2,j

def order(g):
    for n in (1,2,4,8,16):
        if power(g,n)==one: return n
    raise AssertionError(g)

if __name__=='__main__':
    # Verify the automorphisms and D8 action exhaustively on K.
    for a,b in product(K,repeat=2):
        for f in (alpha,beta): assert f(mul(a,b))==mul(f(a),f(b))
    for a,l,r in product(K,L,L):
        assert act(dmul(l,r),a)==act(l,act(r,a))
    N=[g for g in G if image(g)==(0,0)]
    assert len(N)==64 and all(power(g,4)==one for g in N)
    # Class <= 2: all pairs have a product commutator central in N.
    center={g for g in N if all(gmul(g,h)==gmul(h,g) for h in N)}
    def inv(g): return power(g,order(g)-1)
    for a,b in product(N,repeat=2):
        assert gmul(gmul(gmul(a,b),inv(a)),inv(b)) in center
    assert len(center)<len(N)
    counts={q:Counter(order(g) for g in G if image(g)==q) for q in product(range(2),repeat=2)}
    # alpha=(0,1), beta=(3,1), alpha beta=(1,0).
    assert max(counts[0,1])==max(counts[1,1])==4
    assert max(counts[1,0])==8 and 4 in counts[1,0]
    a=next(g for g in G if image(g)==(1,0) and order(g)==8)
    b=next(g for g in G if image(g)==(1,0) and order(g)==4)
    print('group order',len(G),'kernel order',len(N),'kernel center order',len(center))
    print('coset order counts',counts)
    print('same-image unequal fourth powers:',a,power(a,4),b,power(b,4))
