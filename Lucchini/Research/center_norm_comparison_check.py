from itertools import product
from sys import version

def fm(a,b):
    r=(a if b&1 else 0)^((a<<1) if b&2 else 0)
    return r^(7 if r&4 else 0)
def tr(a): return a^fm(a,a)
def det(a,b): return fm(a&3,b>>2)^fm(a>>2,b&3)
def h(v): return ((v&3)^(v>>2)) | ((v>>2)<<2)
def shear(w,z): return z^tr(det(w,z>>1))
def H(z): return (h(z>>1)<<1)|(z&1)
def B(w,z): return shear(w,H(z))
# Six-generator class-two group, all pairwise commutators C, squares 1.
def coc(a,b): return sum(((a>>i)&1)*((b>>j)&1) for i in range(6) for j in range(i))&1
def mul(x,y):
    a,z=x; b,t=y
    return a^b,z^t^coc(a,b)
p=(1,0,3,2,4,5)
def A(a): return sum(((a>>i)&1)<<p[i] for i in range(6))
def corr(a): return sum(((a>>i)&1)*((a>>j)&1) for i in range(6) for j in range(i+1,6) if p[i]>p[j])&1
def beta(w,x):
    a,z=x; return A(a),B(w,z)^corr(a)
def norm(f,x):
    ans=(0,0)
    for _ in range(4): ans=mul(ans,x); x=f(x)
    return ans

def main():
    assert all(any(tr(det(w,v)) for w in range(16)) for v in range(1,16))
    assert all(B(w,B(w,z))==shear(w^h(w),z) for w,z in product(range(16),range(32)))
    count=0
    for j,w,a in product(range(30),range(16),range(64)):
        def d(v): return (1<<(j%5)) if v>>(j//5)&1 else 0
        def alpha(x): return x[0],x[1]^d(x[0])
        n=norm(lambda x:beta(w,x),(a,0)); m=norm(lambda x:alpha(beta(w,x)),(a,0))
        lhs=m[1]^n[1]
        rhs=B(w,d(A(a)))^B(w,B(w,d(A(a))))^d(a)^B(w,d(a))
        assert m[0]==n[0] and lhs==rhs
        base=H(d(A(a)))^d(A(a))^d(a)^H(d(a))
        assert lhs^base==tr(det(w,(d(A(a))^H(d(a)))>>1))
        count+=1
    print(f'Python {version.split()[0]}: {count} nonabelian four-factor norm comparisons PASS')
if __name__=='__main__': main()
