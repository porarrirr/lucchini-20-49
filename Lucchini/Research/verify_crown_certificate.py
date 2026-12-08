"""Verify a fourth-power lattice certificate by direct edge-chain summation.
Usage: python3 verify_crown_certificate.py membership_certificate.txt
No external packages or linear algebra; all coefficients are modulo four.
"""
import sys
from collections import defaultdict

def mul(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return r
M=[[mul(a,b) for b in range(4)] for a in range(4)]
def dot(a,b,c,d):return M[a][b]^M[c][d]
def tup(x):return tuple((x>>(2*i))&3 for i in range(4))
def enc(t):return sum(v<<(2*i) for i,v in enumerate(t))
def matmul(m1,m2):
    a,b,c,d=tup(m1);e,f,g,h=tup(m2)
    return enc((dot(a,e,b,g),dot(a,f,b,h),dot(c,e,d,g),dot(c,f,d,h)))
def determinant(w):
    a,b,c,d=tup(w);return dot(a,d,b,c)
H=[a for a in range(256) if determinant(a)==1];hi={a:i for i,a in enumerate(H)}
assert len(H)==60
I=hi[65];e=I<<8
HM=[[hi[matmul(a,b)] for b in H] for a in H]
A=[]
for h in H:
    a,b,c,d=tup(h)
    row=[]
    for w in range(256):
        x,y,z,t=tup(w);row.append(enc((dot(a,x,b,y),dot(c,x,d,y),dot(a,z,b,t),dot(c,z,d,t))))
    A.append(row)
def op(a,b):return (HM[a>>8][b>>8]<<8)|((a&255)^A[a>>8][b&255])
def good(q):return q>>8==I and determinant(q&255)!=0
G=[e|65,hi[84]<<8,hi[148]<<8];Q=[e];idx={e:0};parent=[-1];pedge=[-1]
for i,q in enumerate(Q):
    for j,g in enumerate(G):
        v=op(q,g)
        if v not in idx:idx[v]=len(Q);Q.append(v);parent.append(i);pedge.append(3*i+j)
assert len(Q)==15360
right=[[idx[op(q,g)] for g in G] for q in Q]
coeff=bytearray(3*len(Q))
def add(edge,a):coeff[edge]=(coeff[edge]+a)%4

def path(i):
    while i:
        yield pedge[i];i=parent[i]

def order_check(q,k):
    assert q!=e and not good(q)
    q2=op(q,q)
    assert (q2==e if k==2 else q2!=e and op(q2,q2)==e)

class Quot:
    def __init__(self,q,k):
        self.k=k;orb=[-1]*len(Q);self.orb=orb;self.orbits=[]
        for i in range(len(Q)):
            if orb[i]>=0:continue
            oo=[];v=i
            for _ in range(k):
                assert orb[v]==-1;orb[v]=len(self.orbits);oo.append(v);v=idx[op(q,Q[v])]
            assert v==i;self.orbits.append(oo)
        nr=[[orb[v] for v in right[oo[0]]] for oo in self.orbits];self.nr=nr
        pp=[-1]*len(nr);ee=[-1]*len(nr);self.pp=pp;self.ee=ee;queue=[0];pp[0]=0
        for i in queue:
            for j,v in enumerate(nr[i]):
                if pp[v]<0:pp[v]=i;ee[v]=3*i+j;queue.append(v)
        assert len(queue)==len(nr)
    def edge(self,x,sign):
        i,j=divmod(x,3)
        for v in self.orbits[i]:add(3*v+j,sign*(4//self.k))
    def cycle(self,x):
        i,j=divmod(x,3);v=self.nr[i][j];assert self.ee[v]!=x
        self.edge(x,1)
        while i:self.edge(self.ee[i],1);i=self.pp[i]
        while v:self.edge(self.ee[v],-1);v=self.pp[v]

counts=defaultdict(int);cur=None;key=None
with open(sys.argv[1]) as f:
    for line in f:
        typ,q,x=map(int,line.split());counts[typ]+=1;assert typ in (1,2,4)
        if typ==1:
            assert x==-1;order_check(q,2)
            for edge in path(idx[q]):
                i,j=divmod(edge,3);add(edge,2);add(3*idx[op(q,Q[i])]+j,2)
        else:
            if key!=(q,typ):order_check(q,typ);cur=Quot(q,typ);key=(q,typ)
            cur.cycle(x)
# Compare on ALL directed positive generator edges, not only non-tree edges.
expected=bytearray(len(coeff));v=0
for _ in range(4):
    expected[3*v]=(expected[3*v]+1)%4;v=right[v][0]
assert v==0 and coeff==expected
print('VERIFIED exact full edge chain modulo 4:',len(coeff),'edges;',dict(counts),'relations')
