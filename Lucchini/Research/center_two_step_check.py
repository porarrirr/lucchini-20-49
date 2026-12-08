"""Exact binary controls for the two-step center / trivial V argument."""
from itertools import product
from sys import version

def mul(a,b):
    r=0
    while b:
        if b&1: r^=a
        b>>=1; a<<=1
        if a&4: a^=7
    return r

def act(h,x):
    a,b,c,d=h; u=x&3; v=x>>2
    return (mul(a,u)^mul(b,v))|((mul(c,u)^mul(d,v))<<2)

def bits(x):
    while x:
        t=x&-x; yield t.bit_length()-1; x^=t

def rank(rows):
    p={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i in p: x^=p[i]
            else: p[i]=x; break
    return len(p)

H=[h for h in product(range(4),repeat=4) if mul(h[0],h[3])^mul(h[1],h[2])==1]
I=(1,0,0,1)
trans=[h for h in H if h!=I and h[0]==h[3]]
assert len(H)==60 and len(trans)==15

def mm(h,g):
    a,b,c,d=h; e,f,j,k=g
    return (mul(a,e)^mul(b,j),mul(a,f)^mul(b,k),mul(c,e)^mul(d,j),mul(c,f)^mul(d,k))

def dual(h,x):
    a,b,c,d=h; inv=(d,b,c,a)
    a,b,c,d=inv; u=mul(a,b); v=mul(c,d)
    delta=mul(u,u)|(mul(v,v)<<2)
    cols=[1|(delta<<1)]+[act(inv,1<<i)<<1 for i in range(4)]
    return sum(((x&z).bit_count()%2)<<i for i,z in enumerate(cols))

def check(name,d,action):
    assert all(action(h,1)==1 for h in H)
    assert all(action(h,action(g,1<<i))==action(mm(h,g),1<<i) for h,g in product(H,repeat=2) for i in range(d))
    W=lambda h,x: act(h,x&15)|(act(h,x>>4)<<4)
    def b(u,v,k):
        return sum(1<<(64*k+8*i+j) for i,j in product(bits(u),bits(v)))
    eq=[]
    for h in H:
        for i,j,k in product(range(8),range(8),range(d)):
            r=b(W(h,1<<i),W(h,1<<j),k)
            for l in range(d):
                if action(h,1<<l)>>k&1: r^=b(1<<i,1<<j,l)
            eq.append(r)
    diag=lambda k: [b(1<<i,1<<i,k) for i in range(8)]+[b(1<<i,1<<j,k)^b(1<<j,1<<i,k) for i in range(8) for j in range(i+1,8)]
    for k in range(1,d): eq+=diag(k)
    r0=rank(eq); assert rank(eq+diag(0))>r0 # BAD polarization is genuinely needed
    for h in trans:
        for i,j,k in product(range(8),range(8),range(d)):
            u,v=1<<i,1<<j
            eq.append(b(W(h,u)^u,v,k)^b(W(h,v)^v,u,k))
    r=rank(eq); assert rank(eq+diag(0))==r
    print(name, 'variables',64*d,'rank before/after BAD',r0,r,'all diagonal rows implied')

if __name__=='__main__':
    check('trivial',1,lambda h,x:x)
    check('trivial + natural',5,lambda h,x:(x&1)|(act(h,x>>1)<<1))
    check('dual affine nonsplit',5,dual)
    check('two trivial + natural',6,lambda h,x:(x&3)|(act(h,x>>2)<<2))
    print('Python',version.split()[0],'PASS')
