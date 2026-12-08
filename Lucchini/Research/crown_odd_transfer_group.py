#!/usr/bin/env python3
"""GF(4), SL2(4), and the crown W semidirect H used by crown_odd_transfer.py."""
from itertools import product

def fm(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return r
M=[[fm(a,b) for b in range(4)] for a in range(4)]
def matmul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return (M[a][e]^M[b][g],M[a][f]^M[b][h],M[c][e]^M[d][g],M[c][f]^M[d][h])
I=(1,0,0,1)
H=[I]+[x for x in product(range(4),repeat=4) if x!=I and M[x[0]][x[3]]^M[x[1]][x[2]]==1]
assert len(H)==60
hi={h:i for i,h in enumerate(H)}
hm=[[hi[matmul(x,y)] for y in H] for x in H]
hinv=[row.index(0) for row in hm]
def act(h,w):
    a,b,c,d=H[h];x,y,z,t=((w>>(2*i))&3 for i in range(4))
    return (M[a][x]^M[b][y])|((M[c][x]^M[d][y])<<2)|((M[a][z]^M[b][t])<<4)|((M[c][z]^M[d][t])<<6)
A=[[act(h,w) for w in range(256)] for h in range(60)]
def mul(x,y):
    h,w=x>>8,x&255;k,v=y>>8,y&255
    return (hm[h][k]<<8)|(w^A[h][v])
def inv(x):
    k=hinv[x>>8];return (k<<8)|A[k][x&255]
def good(g):
    if g>>8:return False
    a,b,c,d=((g>>(2*i))&3 for i in range(4))
    return M[a][d]^M[b][c]!=0
w0=1|(1<<6)
def orderh(i):
    j=i;o=1
    while j:j=hm[j][i];o+=1
    return o
def genH():
    for a in range(1,60):
        if orderh(a)!=3:continue
        for b in range(1,60):
            if orderh(b)!=5:continue
            t=[0];s={0}
            for h in t:
                for g in (a,b):
                    k=hm[h][g]
                    if k not in s:s.add(k);t.append(k)
            if len(t)==60:return a,b
    raise AssertionError
h1,h2=genH();gens=[h1<<8,h2<<8,w0];N=15360
