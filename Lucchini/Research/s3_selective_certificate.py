"""Exact finite certificates for selective fourth powers over F2^4 : SL2(2)."""
from itertools import product
I=(1,0,0,1)
H=[I]+[h for h in product(range(2),repeat=4) if h!=I and h[0]*h[3]^h[1]*h[2]==1]
hi={h:i for i,h in enumerate(H)}
def mm(x,y):
    a,b,c,d=x;e,f,g,h=y
    return (a*e^b*g,a*f^b*h,c*e^d*g,c*f^d*h)
hm=[[hi[mm(x,y)] for y in H] for x in H]
def act(h,w):
    a,b,c,d=H[h];x,y,z,t=[w>>i&1 for i in range(4)]
    return (a*x^b*y)|((c*x^d*y)<<1)|((a*z^b*t)<<2)|((c*z^d*t)<<3)
def mul(g,k):
    h,w=g>>4,g&15;j,v=k>>4,k&15
    return (hm[h][j]<<4)|(w^act(h,v))
a=hi[(0,1,1,1)]<<4;b=hi[(1,1,0,1)]<<4;z=9
G=dict(a=a,b=b,z=z);N=96

def bad(g):
    if mul(mul(g,g),mul(g,g)):return False
    if g>>4:return True
    x,y,u,v=[g>>i&1 for i in range(4)]
    return x*v==y*u
def chain(word,start=0):
    v=[0]*N;g=start
    for i in word:
        if i=='z':v[g]=(v[g]+1)%4
        g=mul(g,G[i])
    return g,v

CERT='''bzz 0 2
bz 9 1
bz 19 1
bzz 8 1
bzz 9 1
bzz 18 1
bz 1 1
bz 8 2
bz 18 3
bzz 19 3
baz 36 1
abz 70 2
abzz 32 1
abz 40 1
abz 7 3
bz 22 3
baz 24 3
abz 66 2
bzz 16 2
bzz 11 1
abzz 0 3
bzz 2 3
abz 64 2
baz 1 1
abz 65 3
abz 69 1
bz 51 3
bz 16 3
abz 35 2
bz 54 3
baz 18 3
baz 16 2
baz 4 3
azbz 65 3
bz 3 1
azbz 0 3
bz 50 1
abz 68 3
bz 17 3
baz 0 1
azbz 64 1
bz 10 1
bzz 10 2
baz 33 1
baz 8 3
abzz 1 3
bz 20 3
abz 5 2
abz 42 1
bzz 17 3
azbz 33 3
abz 6 1
bz 48 2
azbz 32 2
bzz 1 2
bz 0 2
abz 33 2
azbz 34 3
azbz 2 3
abz 67 1
bz 52 3
azbz 1 2
bzz 3 3
baz 32 2'''
LABEL='200201003020003101000001020003301220200000220203000001203222020101001000001000303003000000000001200020201003200203000220003001101000020220003301000222001203000001000000020000101001001003000303000203222001001303003000000000001000020001000101200003020201020301220003200220203000003000001101'

def main():
    assert len(H)==6 and mul(mul(a,a),a)==mul(b,b)==0
    reached={0};todo=[0]
    for g in todo:
        for s in G.values():
            x=mul(g,s)
            if x not in reached:reached.add(x);todo.append(x)
    assert len(reached)==N
    total=[0]*N
    for line in CERT.splitlines():
        w,t,c=line.split();t,c=int(t),int(c)
        g,_=chain(w);assert bad(g)
        end,v=chain(w*4,t);assert end==t
        total=[(x+c*y)%4 for x,y in zip(total,v)]
    assert total==chain('zzzz')[1]
    print('split certificate:',len(CERT.splitlines()),'BAD translated fourth powers; all 96 coordinates agree')
    # Negative control: full free cover, character on edge chains, no averaging.
    lab=list(map(int,LABEL));assert len(lab)==N*3
    assert sum(lab[x*3+2] for x in [0,z,0,z])%4==2
    subs=set()
    for g in range(1,N):
        if not bad(g):continue
        orb=[0,g];g2=mul(g,g)
        if g2:orb.extend([g2,mul(g2,g)])
        subs.add(tuple(sorted(orb)))
    count=0
    for C in sorted(subs):
        m=len(C);ids=[-1]*N;members=[]
        for g in range(N):
            if ids[g]>=0:continue
            r=sorted({mul(c,g) for c in C});k=len(members);members.append(r)
            assert len(r)==m
            for x in r:assert ids[x]<0;ids[x]=k
        edges=[[] for _ in members]
        for k,r in enumerate(members):
            for j,s in enumerate(G.values()):
                v=ids[mul(r[0],s)]
                assert all(ids[mul(x,s)]==v for x in r)
                value=sum(lab[x*3+j] for x in r)*(4//m)%4
                edges[k].append((v,value))
        potential={0:0};todo=[0]
        for u in todo:
            for v,value in edges[u]:
                if v not in potential:potential[v]=(potential[u]+value)%4;todo.append(v)
        assert len(todo)==len(members)
        for u in todo:
            for v,value in edges[u]:
                assert (potential[u]+value-potential[v])%4==0
                count+=1
    print('free-cover character:',len(subs),'BAD cyclic subgroups;',count,'orbit edges; target value 2 mod 4')

if __name__=='__main__':main()
