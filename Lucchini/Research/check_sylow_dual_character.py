"""Check a dual Z/4 character of the full Sylow subgroup relation module.
Run: python3 sylow_verify.py /path/to/base4-certificate.txt
No third-party dependencies. The certificate is indexed by non-tree Cayley edges.
"""
from collections import deque
import sys, hashlib

def f4(a,b):
    # multiplication in F2[t]/(t^2+t+1)
    return ((a if b&1 else 0) ^ ((a<<1) if b&2 else 0)) if not (b&2 and a&2) else ((a if b&1 else 0) ^ (a<<1) ^ 7)

def mul(g,k):
    # coordinate order: (top1,bottom1,top2,bottom2,h), h in F4
    h,v=g>>8,k&255
    return ((g&255)^v^f4(h,(v>>2)&3)^(f4(h,(v>>6)&3)<<4)) | ((h^(k>>8))<<8)

def good(g):
    return g<256 and f4(g&3,(g>>6)&3)!=f4((g>>2)&3,(g>>4)&3)

def main(raw):
    N=1024; gens=[129,4,8,64,128,256,512]; d=len(gens)
    nxt=[[mul(g,a) for a in gens] for g in range(N)]
    seen={0}; tree=set(); queue=deque([0])
    while queue:
        g=queue.popleft()
        for i,v in enumerate(nxt[g]):
            if v not in seen:
                seen.add(v); tree.add((g,i)); queue.append(v)
    assert len(seen)==N
    edges=[(g,i) for g in range(N) for i in range(d) if (g,i) not in tree]
    assert len(edges)==len(raw)==6145 and set(raw)<=set('0123')
    f=[[0]*d for _ in range(N)]
    for (g,i),c in zip(edges,raw):f[g][i]=int(c)
    assert (2*(f[0][0]+f[129][0]))%4==2
    checks=0; num={2:0,4:0}; goods=sum(good(g) for g in range(N))
    for q in range(1,N):
        q2=mul(q,q); q3=mul(q2,q)
        assert mul(q3,q)==0
        o=2 if q2==0 else 4
        if good(q) or (o==4 and q>q3):continue
        num[o]+=1
        orbits=[]; index=[-1]*N
        for g in range(N):
            if index[g]!=-1:continue
            orbit=[]; h=g
            for _ in range(o):
                assert index[h]==-1
                index[h]=len(orbits);orbit.append(h);h=mul(q,h)
            assert h==g;orbits.append(orbit)
        # Directly build the weighted cochain on the quotient graph C\P.
        graph=[]
        for orb in orbits:
            graph.append([(index[nxt[orb[0]][i]],(4//o)*sum(f[g][i] for g in orb)%4) for i in range(d)])
        pot={index[0]:0}; queue=deque([index[0]])
        while queue:
            u=queue.popleft()
            for v,val in graph[u]:
                want=(pot[u]+val)%4
                if v in pot:assert pot[v]==want,(q,u,v)
                else:pot[v]=want;queue.append(v)
                checks+=1
        assert len(pot)==len(orbits)
    print('order',N,'good',goods,'bad cyclic',num,'rank',len(edges),'cochain edge checks',checks,'target value 2','sha256',hashlib.sha256(raw.encode()).hexdigest())

if __name__=='__main__':main(open(sys.argv[1]).read().strip())
