#!/usr/bin/env python3
"""Verify the full Sylow relation-module certificate without elimination.
Usage: python3 crown_full_certificate_check.py [certificate path]
"""
from pathlib import Path
import sys


def run(cert):
    low, high = (int(line, 16) for line in Path(cert).read_text().splitlines())
    # GF(4) = F2[t]/(t^2+t+1), with t encoded as 2.
    product = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    def mul(g,k):
        w,h=g&255,g>>8;v,j=k&255,k>>8
        return w^v^product[h][(v>>2)&3]^(product[h][(v>>6)&3]<<4)^((h^j)<<8)
    def good(g):
        return g<256 and product[g&3][(g>>6)&3]!=product[(g>>2)&3][(g>>4)&3]
    # Base coordinates (a,b,c,d); U(h) sends (a,b) to (a+hb,b).
    w=65
    gens=(4,8,64,128,256,512,w); d=len(gens)
    elems=[0];ix={0:0}
    for a in elems:
        for g in gens:
            b=mul(a,g)
            if b not in ix:ix[b]=len(elems);elems.append(b)
    assert len(elems)==1024 and set(elems)==set(range(1024))
    assert 0<=low<1<<(len(elems)*d) and 0<=high<1<<(len(elems)*d)
    def weight(i,j):
        k=i*d+j
        return ((low>>k)&1)+2*((high>>k)&1)
    assert 2*(weight(0,d-1)+weight(ix[w],d-1))%4==2
    edges=[[ix[mul(a,g)] for g in gens] for a in elems]
    cyclic={}
    for a in elems:
        if not a or good(a):continue
        b=mul(a,a)
        c=(0,a) if b==0 else tuple(sorted((0,a,b,mul(b,a))))
        assert len(set(c))==len(c) and mul(mul(a,b),a)==0
        cyclic[tuple(sorted(c))]=4//len(c)
    counts={2:0,4:0}; checked=0
    for C,scale in cyclic.items():
        counts[len(C)]+=1
        oid=[-1]*len(elems);orbits=[]
        for i,a in enumerate(elems):
            if oid[i]>=0:continue
            orb=[ix[mul(c,a)] for c in C]
            assert len(set(orb))==len(C)
            for k in orb:
                assert oid[k]==-1
                oid[k]=len(orbits)
            orbits.append(orb)
        pot=[None]*len(orbits);pot[0]=0;queue=[0]
        for u in queue:
            for j in range(d):
                v=oid[edges[orbits[u][0]][j]]
                value=(pot[u]+scale*sum(weight(k,j) for k in orbits[u]))%4
                if pot[v] is None:pot[v]=value;queue.append(v)
                else:assert pot[v]==value,(C,u,j)
                checked+=1
        assert len(queue)==len(orbits)
    assert counts=={2:123,4:360}
    print(f'PASS: {counts}; {checked} quotient edges; target evaluates to 2 mod 4')


if __name__=='__main__':
    run(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('crown_full_certificate.txt'))
