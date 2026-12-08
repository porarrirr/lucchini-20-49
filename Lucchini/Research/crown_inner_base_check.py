from itertools import product, permutations

# Q16: x^8=1, y^2=x^4, y*x*y^-1=x^-1.
# D8: r^4=s^2=1, s*r*s^-1=r^-1.
def mul(g,h):
    r,s,x,y=g; R,S,X,Y=h
    return ((r+(-1)**s*R)%4,(s+S)%2,
            (x+(-1)**y*X+4*y*Y)%8,(y+Y)%2)

def pow_(g,n,mul,one):
    v=one
    for _ in range(n): v=mul(v,g)
    return v

G=list(product(range(4),range(2),range(8),range(2)))
one=(0,0,0,0)
pi=lambda g:(g[2]%2,g[3])
K=[g for g in G if pi(g)==(0,0)]
C=[g for g in G if g[3]==0 and all(mul(g,k)==mul(k,g) for k in K)]
assert len(K)==32 and len(C)==16
assert all(pow_(k,4,mul,one)==one for k in K)
assert all(pow_(g,4,mul,one)==one for g in G if pi(g)!=(1,0))
assert any(pow_(g,4,mul,one)!=one for g in G if pi(g)==(1,0))
assert all(pow_(g,2,mul,one)!=one for g in G if pi(g)==(0,1))
# C semidirect C2: coordinates (r in {0,2}, x mod 8, h mod 2).
def lm(g,h):
    r,x,y=g; R,X,Y=h
    return ((r+R)%4,(x+(-1)**y*X)%8,(y+Y)%2)
L=list(product((0,2),range(8),range(2))); l1=(0,0,0)
for r,x,y in L:
    g=(r,0,x,y)
    assert pow_((r,x,y),4,lm,l1)==(pow_(g,4,mul,one)[0],pow_(g,4,mul,one)[2],0)
assert sum(pow_(g,4,lm,l1)!=l1 for g in L)==8

# Count symplectic bases of F2^4; also check the possible shears on a
# one-dimensional radical when the quadratic form is nonzero there.
def b(x,y):
    return (((x&1)*((y>>1)&1)+((x>>1)&1)*(y&1)+
             ((x>>2)&1)*((y>>3)&1)+((x>>3)&1)*((y>>2)&1))%2)
sp=sum(b(a,c)==1 and b(d,e)==1 and
       all(b(u,v)==0 for u in (a,c) for v in (d,e))
       for a,c,d,e in permutations(range(1,16),4))
assert sp==720
q=lambda x: ((x&1)*((x>>1)&1)+((x>>2)&1)*((x>>3)&1)+((x>>4)&1))%2
shears=[f for f in range(16) if all(q(v)==q(v^(((f&v).bit_count()%2)<<4)) for v in range(32))]
assert shears==[0]
print('PASS: 128-element nonsplit example, 32-element transferred group, 720 symplectic bases, 16 radical shears')


# Mixed good witness above (1,1): D8 x (C4^2 semidirect swap C2).
def mm(g,h):
    r,s,a,b,t=g; R,S,A,B,T=h
    if t: A,B=B,A
    return ((r+(-1)**s*R)%4,(s+S)%2,(a+A)%4,(b+B)%4,(t+T)%2)
MG=list(product(range(4),range(2),range(4),range(4),range(2)))
m1=(0,0,0,0,0)
mp=lambda g:((g[2]+g[3])%2,g[4])
MK=[g for g in MG if mp(g)==(0,0)]
MC=[g for g in MG if g[4]==0 and all(mm(g,k)==mm(k,g) for k in MK)]
assert len(MG)==256 and len(MK)==64 and len(MC)==32
assert all((pow_(g,4,mm,m1)!=m1)==(mp(g)==(1,1)) for g in MG)
ML=[(r,0,a,b,t) for r,a,b,t in product((0,2),range(4),range(4),range(2))]
assert len(ML)==64 and sum(pow_(g,4,mm,m1)!=m1 for g in ML)==16
print('PASS: 256-element mixed-witness example; 64-element abelian-kernel transfer')
