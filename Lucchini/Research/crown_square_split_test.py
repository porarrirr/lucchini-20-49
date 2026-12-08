"""Small independent reference tests of the split-closure and matrix-action lemmas."""
import random
rng=random.Random(2049)
def add(p,x):
    while x:
        k=x.bit_length()-1
        if k in p:x^=p[k]
        else:p[k]=x;return True
    return False
def reduce(p,x):
    for k in sorted(p,reverse=True):
        if x>>k&1:x^=p[k]
    return x
def lin(cols,x):
    y=0
    while x:
        t=x&-x;y^=cols[t.bit_length()-1];x^=t
    return y
def close(p,acts):
    q=list(p.values())
    for x in q:
        for a in acts:
            y=lin(a,x)
            if add(p,y):q.append(y)
    return p
for trial in range(2000):
    a=rng.randrange(1,12);b=rng.randrange(1,12);m=a+b
    acts=[]
    for _ in range(3):
        c=[1<<i for i in range(m)]
        for j in range(3*m):
            s=rng.randrange(m);t=rng.randrange(m)
            if s!=t and not(s>=a and t<a):
                c=[v^((v>>s&1)<<t) for v in c]
        acts.append(c)
    rows=[(1<<i)|(rng.getrandbits(b)<<a) for i in range(a)]
    rows += [rng.getrandbits(m) for _ in range(rng.randrange(1,20))]
    direct=close({},[])
    for x in rows:add(direct,x)
    close(direct,acts)
    frame=rows[:a];mask=(1<<a)-1
    def residual(x):
        return (x^lin(frame,x&mask))>>a
    cp={}
    for x in rows:add(cp,residual(x))
    for x in frame:
        for A in acts:add(cp,residual(lin(A,x)))
    close(cp,[[x>>a for x in A[a:]] for A in acts])
    rebuilt={}
    for x in frame:add(rebuilt,x)
    for x in cp.values():add(rebuilt,x<<a)
    assert len(rebuilt)==len(direct)
    assert all(reduce(direct,x)==0 for x in rebuilt.values())
    assert all(reduce(rebuilt,x)==0 for x in direct.values())
print('PASS 2000 exact split closure vs full closure comparisons')
def gam(v,d):
    out=0;k=0
    for i in range(d):
        for j in range(i,d):
            out|=((v>>i&1)&(v>>j&1))<<k;k+=1
    return out
def transform(z,cols,d):
    rows=[0]*d;k=0
    for i in range(d):
        for j in range(i,d):
            if z>>k&1:
                rows[i]|=1<<j;rows[j]|=1<<i
            k+=1
    r=[lin(cols,x) for x in rows]
    t=[sum(((r[i]>>j)&1)<<i for i in range(d)) for j in range(d)]
    u=[lin(cols,x) for x in t]
    assert all((u[i]>>j&1)==(u[j]>>i&1) for i in range(d) for j in range(d))
    k=0;out=0
    for i in range(d):
        for j in range(i,d):out|=(u[i]>>j&1)<<k;k+=1
    return out
for d in [1,2,3,7,8,9,31,32,33,63,64,65,173]:
    for _ in range(20):
        cols=[rng.getrandbits(d) for _ in range(d)]
        v=rng.getrandbits(d);w=rng.getrandbits(d)
        x=gam(v,d)^gam(w,d)
        assert transform(x,cols,d)==gam(lin(cols,v),d)^gam(lin(cols,w),d)
print('PASS 260 symmetric-square action comparisons')
