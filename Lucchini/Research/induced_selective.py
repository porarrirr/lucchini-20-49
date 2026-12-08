"""Odd-index induced universal extension; exact binary linear algebra."""
from full_sylow_selective import *
from itertools import product
from functools import lru_cache

def main():
    L=check(return_data=True);k=L['k']; n=L['n'];words=L['words']; coord=L['coord'];gmul=L['gmul'];nxt=L['nxt'];d=L['d'];mats=L['mats']; mask=(1<<k)-1
    start=perf_counter()
    def dot(a,b,c,d):return M[a][b]^M[c][d]
    def mm(g,h):
        a,b,c,d=g;e,f,i,j=h
        return (dot(a,e,b,i),dot(a,f,b,j),dot(c,e,d,i),dot(c,f,d,j))
    def inv(h):a,b,c,d=h;return (d,b,c,a)
    I=(1,0,0,1);H=[h for h in product(range(4),repeat=4) if dot(h[0],h[3],h[1],h[2])==1];T=[(1,t,0,1) for t in range(4)]
    reps=[];cos={}
    for h in [I]+H:
        if h in cos:continue
        i=len(reps);reps.append(h)
        for t,z in enumerate(T):cos[mm(h,z)]=(i,t)
    assert len(reps)==15
    def mv(h,u):a,b,c,d=h;return dot(a,u&3,b,u>>2)|(dot(c,u&3,d,u>>2)<<2)
    def alpha(h,p):return mv(h,p&15)|(mv(h,(p>>4)&15)<<4)|(p&~255)
    pmul=L['pmul']
    def mulE(q,r):p,h=q;v,g=r;return pmul(p,alpha(h,v)),mm(h,g)
    def invE(q):p,h=q;return alpha(inv(h),pmul(p,0)^pmul(p,p)),inv(h)
    h3=(0,1,1,1);h5=(0,1,1,2);x=(1|(4<<4),I)
    # x above has det 1 of trace zero; choose det of trace one.
    x=(1|(8<<4),I)
    assert pmul(x[0],x[0])==256
    egens=[x,(0,h3),(0,h5)];identity=(0,I)
    def power(q,a):
        r=identity
        for _ in range(a):r=mulE(r,q)
        return r
    assert all(mulE(g,invE(g))==identity for g in egens)
    def labels(q):
        p,h=q;out=[]
        for r in reps:
            j,t=cos[mm(h,r)];out.append((j,alpha(inv(reps[j]),p)+n*t))
        return out
    def table(cols):
        out=[]
        for i in range(0,k,8):
            a=[0];
            for c in cols[i:i+8]:a += [u^c for u in a]
            out.append(a)
        return out
    def apply(tab,v):
        r=0;i=0
        while v:
            r^=tab[i][v&255];v>>=8;i+=1
        return r
    tabs=[table(m) for m in mats]
    def lact(l,v):
        for j in reversed(words[l]):v=apply(tabs[j],v)
        return v
    @lru_cache(None)
    def ltab(l):return table([lact(l,1<<i) for i in range(k)])
    def induced(q):return [(j,ltab(l)) for j,l in labels(q)]
    def actG(A,v):
        r=0;i=0
        while v:
            w=v&mask
            if w:
                j,t=A[i];r^=apply(t,w)<<(j*k)
            v>>=k;i+=1
        return r
    def fourth(q):
        labs=labels(q);out=0
        for i in range(15):
            j=i;ls=[]
            for _ in range(4):j,l=labs[j];ls.append(l)
            assert j==i
            z=0;v=0
            for l in reversed(ls):
                for a in words[l]:v^=1<<(d*z+a);z=nxt[z][a]
            assert z==0
            out^=coord(v)<<(i*k)
        return out
    bad={(p,h) for h in H if h!=I and mm(h,h)==I for p in range(n) if power((p,h),2)!=identity}
    assert len(bad)==7200
    # bad cardinality = 15*480
    qreps=[];remaining=set(bad)
    while remaining:
        q=min(remaining);qreps.append(q);remaining.remove(q);todo=deque([q])
        while todo:
            z=todo.popleft()
            for g in egens:
                y=mulE(g,mulE(z,invE(g)))
                assert y in bad
                if y in remaining:remaining.remove(y);todo.append(y)
    print('global bad classes',len(qreps),'time',perf_counter()-start,flush=True)
    D=Basis();todo=deque()
    def add(v):
        if D.add(v):todo.append(v)
    GA=[induced(g) for g in egens]
    for q in qreps:
        A=induced(q);add(fourth(q));seen=set()
        for b in range(15):
            if b in seen:continue
            j=b
            while j not in seen:seen.add(j);j=A[j][0]
            for i in range(k):
                v=1<<(b*k+i);w=actG(A,v);y=actG(A,w);z=actG(A,y);add(v^w^y^z)
        print('seed rank',len(D.b),'time',perf_counter()-start,flush=True)
    while todo:
        v=todo.popleft()
        for A in GA:add(actG(A,v))
    goods=[(p,I) for p in range(n) if pmul(p,p)!=0]
    survivors=[q for q in goods if D.full(fourth(q))]
    # Norms of good elements must vanish on every module satisfying the
    # local bad norm identities; check in the regular group algebra.
    N=Basis();nloc=L['N'];local_bad=L['bad'];local_good=L['good']
    for b in local_bad:
        b2=gmul(b,b)
        for a in range(n):
            if a<gmul(b2,a):
                N.add(sum(1<<gmul(t,a) for t in [0,b,b2,gmul(b,b2)]))
    outside=[g for g in local_good if N.full(sum(1<<t for t in [0,g,gmul(g,g),gmul(g,gmul(g,g))]))]
    print('regular local norm span rank',len(N.b),'good norms outside',len(outside),flush=True)
    print('induced dimension',15*k,'relations rank',len(D.b),'quotient dim',15*k-len(D.b),'good survivors',len(survivors),'of',len(goods),'time',perf_counter()-start,flush=True)
    assert (len(D.b),len(survivors),len(outside))==(4756,0,0)
if __name__=='__main__':main()
