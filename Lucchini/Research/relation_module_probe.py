"""Exact Z/4 relation-module subset test, not a nonmembership certificate.
Python 3.13, standard library; run directly from repository root.
"""
from itertools import product
from time import perf_counter
import resource

def fmul(x,y):
    z=0
    while y:
        if y&1:z^=x
        y>>=1;x<<=1
        if x&4:x^=7
    return z
MUL=[[fmul(x,y) for y in range(4)] for x in range(4)]
def det(u,v):return MUL[u[0]][v[1]]^MUL[u[1]][v[0]]
def act(h,v):
    a,b,c,d=h;x,y=v
    return MUL[a][x]^MUL[b][y],MUL[c][x]^MUL[d][y]
def matmul(h,j):
    a,c=act(h,(j[0],j[2]));b,d=act(h,(j[1],j[3]));return a,b,c,d
H=[h for h in product(range(4),repeat=4) if det((h[0],h[2]),(h[1],h[3]))==1]
HD={h:i for i,h in enumerate(H)};I=HD[(1,0,0,1)];ID=I*256
HM=[[HD[matmul(h,j)] for j in H] for h in H]
def horder(h):
    x=h;n=1
    while x!=I:x=HM[x][h];n+=1
    return n
HO=[horder(h) for h in range(60)]
def pack(v):return sum(x<<(2*i) for i,x in enumerate(v))
def unpack(w):return tuple((w>>(2*i))&3 for i in range(4))
HA=[[pack(act(h,unpack(w)[:2])+act(h,unpack(w)[2:])) for w in range(256)] for h in H]
N=60*256;W0=pack((1,0,0,1));S=[ID+W0,HO.index(3)*256,HO.index(5)*256]
def gm(g,j):
    h,w=divmod(g,256);k,u=divmod(j,256)
    return HM[h][k]*256+(w^HA[h][u])
def powers(g,n):
    x=ID
    for _ in range(n):yield x;x=gm(x,g)
def deficient(w):
    v=unpack(w);return det(v[:2],v[2:])==0

def add(a,b):
    x,y=a;u,v=b;return x^u,y^v^(x&u)
def sub(a,b):
    x,y=b;return add(a,(x,y^x))
class Echelon:
    def __init__(self,n):
        self.even=[0]*n;self.odd=[None]*n;self.erank=0;self.orank=0;self.steps=0;self.masks=None
    def compress_even(self):
        rows=self.even; self.masks=[]
        for k,r in enumerate(rows):
            if r:continue
            v=1<<k
            for p in range(len(rows)-1,-1,-1):
                if rows[p] and ((rows[p]&v).bit_count()&1):v|=1<<p
            assert all(not ((r&v).bit_count()&1) for r in rows if r)
            self.masks.append(v)
        self.even=[0]*len(self.masks)
    def reduce_even(self,x):
        if self.masks is not None:
            x=sum(((m&x).bit_count()&1)<<i for i,m in enumerate(self.masks))
        while x:
            p=(x&-x).bit_length()-1;r=self.even[p]
            if not r:break
            x^=r
        return x
    def addeven(self,x):
        x=self.reduce_even(x)
        if x:
            p=(x&-x).bit_length()-1;self.even[p]=x;self.erank+=1
    def add(self,x,y):
        while x:
            p=(x&-x).bit_length()-1;r=self.odd[p]
            if r is None:
                if (y>>p)&1:y^=x
                self.odd[p]=(x,y);self.orank+=1;self.addeven(x);return
            a,b=r
            if not (y>>p)&1:b^=a
            y^=b^(x&a);x^=a;self.steps+=1
        self.addeven(y)

def main():
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--norms",action="store_true",help="continue the expensive incomplete norm-row exploration")
    args=parser.parse_args()
    start=perf_counter()
    def log(*a):print(f'{perf_counter()-start:.2f}s',*a,'rss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
    print('generators',[(unpack(g%256),H[g//256],HO[g//256]) for g in S],flush=True)
    right=[[gm(g,s) for s in S] for g in range(N)]
    parent=[-1]*N;ped=[-1]*N;parent[ID]=ID;order=[ID]
    for g in order:
        for i,t in enumerate(right[g]):
            if parent[t]<0:parent[t]=g;ped[t]=3*g+i;order.append(t)
    assert len(order)==N
    tree=set(ped);tree.discard(-1)
    elim={};removed=set()
    for i,k in ((1,3),(2,5)):
        seen=set()
        for g in range(N):
            if g in seen:continue
            v=g;edges=[]
            for _ in range(k):
                seen.add(v);e=3*v+i
                if e not in tree:edges.append(e)
                v=right[v][i]
            assert v==g and edges
            chosen=edges.pop();removed.add(chosen);elim[chosen]=edges
    bas=[e for e in range(3*N) if e not in tree and e not in removed];idx={e:i for i,e in enumerate(bas)};d=len(bas)
    assert d==22529
    proj=[(0,0)]*(3*N)
    for e,i in idx.items():proj[e]=(1<<i,0)
    for e,es in elim.items():
        m=sum(1<<idx[a] for a in es);proj[e]=(m,m)
    target=proj[3*ID][0]^proj[3*S[0]][0];assert target
    log('basis',d,'tree',len(tree),'removed',len(removed))
    B=Echelon(d)
    def status(label):
        r=B.reduce_even(target);log(label,'odd',B.orank,'even',B.erank,'survives',bool(r),'steps',B.steps);return bool(r)
    def leftmap(g):return [gm(g,j) for j in range(N)]
    for si,s in enumerate(S):
        L=leftmap(s);P=[0]*N
        for g in order[1:]:
            e=ped[g];P[g]=P[parent[g]]^proj[3*L[e//3]+e%3][0]
        for e in bas:
            g,i=divmod(e,3);a=P[g]^P[right[g][i]]^proj[3*L[g]+i][0]^(1<<idx[e]);B.addeven(a)
        if not status(f'coinvariants {si}'):return
    B.compress_even()
    log("compressed even dimension",len(B.masks))
    def path(g):
        a=[]
        while g!=ID:a.append(ped[g]);g=parent[g]
        return a
    def lpower(q,left=ID):
        P=(0,0);es=path(q)
        for qa in powers(q,4):
            a=gm(left,qa)
            for e in es:P=add(P,proj[3*gm(a,e//3)+e%3])
        return P
    forb=[]
    for h in range(60):
        if h==I:forb.extend(h*256+w for w in range(256) if deficient(w))
        elif HO[h]==2:forb.extend(h*256+w for w in range(256))
    assert len(forb)==3916
    for q in forb:
        if gm(q,q)==ID:
            a,b=lpower(q);assert not a;B.addeven(b)
    if not status('forbidden involution lifts'):return
    for q in forb:
        if gm(q,q)!=ID:
            a,b=lpower(q);B.add(a,b)
    if not status('all chosen forbidden fourth powers'):return
    for j,s in enumerate(S):
        for q in forb:
            if gm(q,q)!=ID:
                a,b=lpower(q,s);B.add(a,b)
        if not status(f'generator translate {j}'):return
    if not args.norms:
        log('Target survives this subset; no nonmembership conclusion.')
        return
    h=HO.index(2);image={w^HA[h][w] for w in range(256)};seen=set();reps=[]
    for w in range(256):
        if w in seen:continue
        seen.update(w^u for u in image);q=h*256+w
        if gm(q,q)!=ID:reps.append(q)
    assert len(reps)==15
    for j,q in enumerate(reps):
        Ls=[leftmap(a) for a in powers(q,4)];ne=[(0,0)]*(3*N)
        for e in range(3*N):
            g,i=divmod(e,3);p=(0,0)
            for L in Ls:p=add(p,proj[3*L[g]+i])
            ne[e]=p
        P=[(0,0)]*N
        for g in order[1:]:P[g]=add(P[parent[g]],ne[ped[g]])
        for k,e in enumerate(bas):
            g,i=divmod(e,3);a,b=sub(add(P[g],ne[e]),P[right[g][i]]);B.add(a,b)
            if k%2048==2047 and not B.reduce_even(target):status(f'norm class {j}, row {k+1}');return
        if not status(f'norm class {j}'):return
    log('Target still survives this subset; no nonmembership conclusion.')
if __name__=='__main__':main()
