#!/usr/bin/env python3
"""Reconstruct selected transfer rows independently; verify a contradiction over F2.
Usage: python3 crown_verify_certificate.py crown_selected_rows.txt [output_subset.txt]
The input consists of (four subgroup elements, source vertex, generator index, RHS).
"""
from itertools import product
from collections import defaultdict
from pathlib import Path
import sys

def fm(a,b):
    r=0
    while b:
        if b&1:r^=a
        a<<=1;b>>=1
        if a&4:a^=7
    return r
F=[[fm(a,b) for b in range(4)] for a in range(4)]
def matmul(g,h):
    a,b,c,d=g;e,f,i,j=h
    return F[a][e]^F[b][i],F[a][f]^F[b][j],F[c][e]^F[d][i],F[c][f]^F[d][j]
I=(1,0,0,1)
H=[I]+[h for h in product(range(4),repeat=4) if h!=I and F[h[0]][h[3]]^F[h[1]][h[2]]==1]
idx={h:i for i,h in enumerate(H)}
ht=[[idx[matmul(g,h)] for h in H] for g in H]
def order(h):
    r=h;k=1
    while r!=I:r=matmul(r,h);k+=1
    return k
A=[]
for a,b,c,d in H:
    def mv(v):
        x,y=v&3,v>>2
        return (F[a][x]^F[b][y])|((F[c][x]^F[d][y])<<2)
    A.append([mv(w&15)|(mv(w>>4)<<4) for w in range(256)])
def mul(g,k):
    a,b=g>>8,k>>8
    return (g&255)^A[a][k&255]^(ht[a][b]<<8)
n=15360;h3=idx[(0,1,1,1)]<<8;h5=next(i for i,h in enumerate(H) if order(h)==5)<<8
G=(h3,h5,65);right=[[mul(g,h) for h in G] for g in range(n)]
L=[0];x=h5
while x:L.append(x);x=mul(x,h5)
assert len(L)==5

def quotient(C):
    orb=[-1]*n;mem=[]
    for g in range(n):
        if orb[g]>=0:continue
        O=[mul(x,g) for x in C];j=len(mem);mem.append(O)
        assert len(set(O))==len(C)
        for x in O:assert orb[x]<0;orb[x]=j
    return orb,mem
lo,lmem=quotient(L)
tree=set();seen={0};queue=[0]
for g in queue:
    for i in range(3):
        x=lo[right[lmem[g][0]][i]]
        if x not in seen:seen.add(x);queue.append(x);tree.add((g,i))
assert len(seen)==3072
var={}
for g in range(len(lmem)):
    for i in range(3):
        if (g,i) not in tree:var[(g,i)]=len(var)
assert len(var)==6145
alpha=[]
for g in range(n):
    u=g&15
    row=[]
    for x in G:
        v=(A[g>>8][x&255]>>4)&15
        row.append((F[u&3][v>>2]^F[u>>2][v&3])&1)
    alpha.append(row)

def get_rows(records):
    by=defaultdict(list)
    for j,record in enumerate(records):by[tuple(record[:4])].append((j,*record[4:]))
    out=[None]*len(records)
    for C,rs in by.items():
        assert C[0]==0 and len(set(C))==4
        assert all(mul(x,y) in C for x in C for y in C)
        assert any(mul(x,x)!=0 for x in C)
        for x in C:
            if mul(x,x):assert x>>8
        orb,mem=quotient(C);k=len(mem);assert k==3840
        edges=[]
        for O in mem:
            row=[]
            for i in range(3):
                v=s=0
                for x in O:
                    j=var.get((lo[x],i))
                    if j is not None:v^=1<<j
                    s+=alpha[x][i]
                row.append((v,s))
            edges.append(row)
        paths={0:(0,0)};tree=set();queue=[0]
        for g in queue:
            v,s=paths[g]
            for i in range(3):
                h=orb[right[mem[g][0]][i]]
                if h not in paths:
                    a,b=edges[g][i];paths[h]=(v^a,(s+b)%4);tree.add((g,i));queue.append(h)
        assert len(paths)==k
        for j,src,i,expected in rs:
            g=orb[src];assert mem[g][0]==src and (g,i) not in tree
            h=orb[right[src][i]];v,s=paths[g];a,b=edges[g][i];u,t=paths[h]
            rhs=(s+b-t)%4;assert rhs in (0,2) and rhs//2==expected
            out[j]=(v^a^u,rhs//2)
    assert all(r is not None for r in out)
    return out

records=[list(map(int,l.split())) for l in Path(sys.argv[1]).read_text().splitlines() if l.strip()]
assert all(len(r)==7 for r in records)
rows=get_rows(records)
basis={};conflict=None
for j,(v,b) in enumerate(rows):
    c=1<<j
    while v:
        i=v.bit_length()-1
        if i not in basis:basis[i]=(v,b,c);break
        w,d,k=basis[i];v^=w;b^=d;c^=k
    else:
        if b:conflict=c;break
assert conflict is not None
selected=[j for j in range(len(rows)) if conflict>>j&1]
v=b=0
for j in selected:a,d=rows[j];v^=a;b^=d
assert v==0 and b==1
print('input rows',len(rows),'rank',len(basis),'certificate rows',len(selected),'XOR coefficients',v,'XOR RHS',b)
if len(sys.argv)>2:Path(sys.argv[2]).write_text(''.join(' '.join(map(str,records[j]))+'\n' for j in selected))
