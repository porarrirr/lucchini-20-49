#!/usr/bin/env python3
"""Independent exact checker of a selective-order-eight wreath certificate."""
from itertools import product
from pathlib import Path
from time import monotonic
import argparse

def verify(mode, certificate):
    q=2 if mode=='small' else 4
    bits=q.bit_length()-1; mask=q-1; wm=(1<<(4*bits))-1
    def fm(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1;a<<=1
            if a&q:a^=3 if q==2 else 7
        return r
    def enc(a,b,c,d):return a|(b<<bits)|(c<<(2*bits))|(d<<(3*bits))
    I=(1,0,0,1)
    def mm(a,b):return tuple(fm(a[2*i],b[j])^fm(a[2*i+1],b[2+j]) for i in range(2) for j in range(2))
    hs=[I]+[h for h in product(range(q),repeat=4) if h!=I and fm(h[0],h[3])^fm(h[1],h[2])==1] if mode=='global' else [(1,a,0,1) for a in range(q)]
    hi={h:i for i,h in enumerate(hs)};ht=[[hi[mm(h,k)] for k in hs] for h in hs]
    acts=[]
    for a,b,c,d in hs:
        row=[]
        for w in range(wm+1):
            e,f,g,h=[(w>>(i*bits))&mask for i in range(4)]
            row.append(enc(fm(a,e)^fm(b,f),fm(c,e)^fm(d,f),fm(a,g)^fm(b,h),fm(c,g)^fm(d,h)))
        acts.append(row)
    def mul(a,b):
        h=a>>(4*bits);k=b>>(4*bits)
        return ((a&wm)^acts[h][b&wm])|(ht[h][k]<<(4*bits))
    x=enc(1,0,0,1)
    if mode=='global':gens=[x,hi[(0,1,1,1)]<<(4*bits),hi[(0,1,1,2)]<<(4*bits)]
    elif mode=='small':gens=[x,enc(0,1,0,0),enc(0,0,0,1),1<<(4*bits)]
    else:gens=[x,enc(0,1,0,0),enc(0,2,0,0),enc(0,0,0,2),1<<(4*bits),2<<(4*bits)]
    d=len(gens);elems=[0];pos={0:0};tree=set();adj=[]
    for a in elems:
        row=[]
        for j,g in enumerate(gens):
            b=mul(a,g)
            if b not in pos:pos[b]=len(elems);elems.append(b);tree.add((pos[a],j))
            row.append(pos[b])
        adj.append(row)
    n=len(elems);m=n*d-n+1
    assert n==len(hs)*(wm+1)
    lo,hi=map(lambda s:int(s,16),Path(certificate).read_text().split())
    assert 0<=lo<1<<m and 0<=hi<1<<m
    weights=[];k=0
    for i in range(n):
        row=[]
        for j in range(d):
            if (i,j) in tree:row.append(0)
            else:row.append(((lo>>k)&1)+2*((hi>>k)&1));k+=1
        weights.append(row)
    assert k==m
    def good(a):
        if a>>(4*bits):return False
        e,f,g,h=[(a>>(i*bits))&mask for i in range(4)]
        return fm(e,h)!=fm(f,g)
    assert good(x) and mul(x,x)==0
    assert 2*(weights[0][0]+weights[pos[x]][0])%4==2
    bad2=[];bad4=[];allgood=0
    for a in elems:
        b=mul(a,a)
        if good(a):allgood+=1;assert b==0
        elif b==0 and a:bad2.append(a)
        elif b and mul(b,b)==0 and a<mul(a,b):bad4.append(a)
    def check(a,order):
        # Quotient by LEFT multiplication by <a>. All closed walks have zero
        # weight iff the scaled orbit-edge weights are a gradient.
        left=[pos[mul(a,b)] for b in elems];orbit=[-1]*n;reps=[];orbits=[]
        for i in range(n):
            if orbit[i]>=0:continue
            r=len(reps);reps.append(i);o=[];v=i
            for _ in range(order):
                assert orbit[v]<0;orbit[v]=r;o.append(v);v=left[v]
            assert v==i;orbits.append(o)
        pot=[None]*len(reps);pot[0]=0;queue=[0]
        for i in queue:
            r=reps[i];p=pot[i];o=orbits[i]
            for j in range(d):
                t=orbit[adj[r][j]];value=(p+(4//order)*sum(weights[v][j] for v in o))%4
                if pot[t] is None:pot[t]=value;queue.append(t)
                else:assert pot[t]==value,(a,order,i,j,pot[t],value)
        assert len(queue)==len(reps)
    start=monotonic()
    for a in bad2:check(a,2)
    for a in bad4:check(a,4)
    print(f'PASS {mode}: vertices={n} edge_generators={d} rank={m} good={allgood} bad_involutions={len(bad2)} bad_order4_cyclic={len(bad4)} x^4_value=2 seconds={monotonic()-start:.3f}')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('mode',choices=['small','full','global']);p.add_argument('certificate');a=p.parse_args();verify(a.mode,a.certificate)
