"""Independent Z/4 certificate for local selective order-eight extensions.
Run: python3 Lucchini/Research/local_crown_z4_certificate.py
No external packages. F4 encoded as 0,1,t,t+1, t^2=t+1.
"""
M=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
I=(1,0,0,1); O=(0,0,0,0)
T=(1,1,0,1); U=(1,2,0,1); S=(0,1,1,1)
def mat(a,b):
    return tuple(M[a[2*i]][b[j]]^M[a[2*i+1]][b[j+2]]
                 for i in range(2) for j in range(2))
def mul(a,b):
    return (tuple(x^y for x,y in zip(a[0],mat(a[1],b[0]))),
            mat(a[1],b[1]))
def good(q):
    w,h=q
    return h==I and (M[w[0]][w[3]]^M[w[1]][w[2]])!=0
def order(q):
    x=(O,I)
    for i in range(1,13):
        x=mul(x,q)
        if x==(O,I): return i
    raise AssertionError(q)
CASES = [
    ("S96", [(I,I),(O,T),(O,S)], 96,58,6,
     "209c4044962900924120be490c8240245001008200008040208208248040208201040008",
     "ce001f481c36d2618220a422000041000221232132200048c84280408002000000000000"),
    ("T32", [(I,I),(O,T),(O,U)], 32,28,4,
     "209240009248040209040008","c212b57a3154002000000000"),
    ("T64", [(I,I),(O,T),(O,U),((0,0,0,2),I)], 64,56,8,
     "1311210107015113bd111b791216812c100ac611000001001000100110000010",
     "220b6b244502e2b860020823a56c0161cc0000020000000000000000000000"),
    ("S384", [(I,I),(O,T),(O,S),((0,2,0,0),I)], 384,220,36,
     "39101101000101110111111e6e111100010018003092210111111300511510110110001511811111111100101101b001011011136f11113101111131110100000130011210011310001001011050011110101000105011001100100011011000100100130101110711001000010000011000010110300110110001001000101011101100051101101000010101000010110111000101000100001000101010000101000101110110001101000100101100001100001010010000100110000010",
     "6907bbc69937bc6634020010030680370863457722b222001400160060066146c4d6000068461220008600634201a101011001120a00f02044c0020102a232000007000220001600000101011061106800f00640440c0606181100c4610201011111001226a0262200404200016246228110000000000010001011111001026a02620004001020001102410000100062024010000000620110000000100001000620240000000102000002000000001000000002000000000000000000000000"),
]
def verify(case):
    name,gens,size,bcount,gcount,low,high=case
    Q=[(O,I)]; idx={Q[0]:0}; words=[()]
    for q in Q:
        for j,s in enumerate(gens):
            t=mul(q,s)
            if t not in idx:
                idx[t]=len(Q); Q.append(t)
                words.append(words[idx[q]]+(j,))
    n=len(Q); d=len(gens)
    assert n==size
    R=[[idx[mul(q,s)] for s in gens] for q in Q]
    def path(v,word):
        edges=[]
        for j in word:
            edges.append(v*d+j); v=R[v][j]
        return edges,v
    paths=[path(0,w)[0] for w in words]
    cycles=[]
    for g in range(n):
        for j in range(d):
            pos=paths[g]+[g*d+j]; neg=paths[R[g][j]]
            if pos!=neg: cycles.append((pos,neg))
    assert len(cycles)==1+n*(d-1)
    B=[i for i,q in enumerate(Q) if order(q) in (1,2,4) and not good(q)]
    assert len(B)==bcount and sum(map(good,Q))==gcount
    l,h=int(low,16),int(high,16)
    assert (l|h).bit_length()<=n*d
    values=[((l>>j)&1)+2*((h>>j)&1) for j in range(n*d)]
    def weight(es):return sum(values[e] for e in es)
    edge,v=path(0,(0,)*4)
    assert v==0 and good(gens[0]) and weight(edge)%4==2
    for i in B:
        for g in range(n):
            es,v=path(g,words[i]*4)
            assert v==g and weight(es)%4==0
        powers=[0,i,idx[mul(Q[i],Q[i])]]
        powers+=[idx[mul(Q[powers[-1]],Q[i])]]
        L=[[idx[mul(Q[a],q)] for q in Q] for a in powers]
        nv=[sum(values[row[e//d]*d+e%d] for row in L)%4 for e in range(n*d)]
        for pos,neg in cycles:
            assert (sum(nv[e] for e in pos)-sum(nv[e] for e in neg))%4==0
    print(name,n,len(B),len(B)*n,len(B)*len(cycles),"target value 2")
if __name__=="__main__":
    for case in CASES:verify(case)
