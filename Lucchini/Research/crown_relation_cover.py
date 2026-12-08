#!/usr/bin/env python3
"""Exact mod-4 relation-module tests for local subgroups of a crown.
Python standard library only; not a proof or refutation of 20.49.
"""
from collections import deque
from time import monotonic
import argparse

def run(q, mode):
    bits=q.bit_length()-1; mask=q-1; wm=(1<<(4*bits))-1
    def fm(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1;a<<=1
            if a&q:a^=(3 if q==2 else 7)
        return r
    def enc(a,b,c,d,h=0):
        return a|(b<<bits)|(c<<(2*bits))|(d<<(3*bits))|(h<<(4*bits))
    def mul(g,k):
        w,h=g&wm,g>>(4*bits); v,j=k&wm,k>>(4*bits)
        return w^v^fm(h,(v>>bits)&mask)^(fm(h,(v>>(3*bits))&mask)<<(2*bits))^((h^j)<<(4*bits))
    def good(g):
        if g>>(4*bits):return False
        a,b,c,d=[(g>>(i*bits))&mask for i in range(4)]
        return fm(a,d)!=fm(b,c)
    if mode=='s3':
        # GL2(2), with matrix identity 9 encoded as H=0 by XOR 9.
        def matmul(a,b):
            a,b=a^9,b^9
            c=0
            for i in range(2):
                for j in range(2):
                    z=0
                    for k in range(2):z^=((a>>(2*i+k))&1)*((b>>(2*k+j))&1)
                    c|=z<<(2*i+j)
            return c^9
        def mul(g,k):
            w,h=g&15,g>>4;v,j=k&15,k>>4;mat=h^9
            def act(x):
                return (((mat&1)*(x&1))^(((mat>>1)&1)*(x>>1)))|((((mat>>2)&1)*(x&1)^((mat>>3)&1)*(x>>1))<<1)
            return w^act(v&3)^(act(v>>2)<<2)^(matmul(h,j)<<4)
        gens=[2<<4,4<<4]
    elif mode=='small':
        gens=[enc(0,1,0,0),enc(0,0,0,1),enc(0,0,0,0,1)]
    elif mode=='one-column':
        gens=[enc(1,0,0,0),enc(2,0,0,0),enc(0,0,0,1),enc(0,0,0,0,1),enc(0,0,0,0,2)]
    elif mode=='two-columns':
        gens=[enc(0,1,0,0),enc(0,0,0,1),enc(0,0,0,0,1),enc(0,0,0,0,2)]
    else:
        gens=[enc(0,1,0,0),enc(0,2,0,0),enc(0,0,0,1),enc(0,0,0,2),enc(0,0,0,0,1),enc(0,0,0,0,2)]
    w=enc(1,0,0,1);gens.append(w);d=len(gens)
    paths={0:[]};tree=set(); queue=deque([0])
    while queue:
        a=queue.popleft()
        for i,g in enumerate(gens):
            b=mul(a,g)
            if b not in paths:
                paths[b]=paths[a]+[(a,i,1)];tree.add((a,i));queue.append(b)
    elems=sorted(paths);n=len(elems)
    edges=[(a,i) for a in elems for i in range(d) if (a,i) not in tree]
    idx={e:i for i,e in enumerate(edges)};m=len(edges)
    def basispath(a,i):
        b=mul(a,gens[i])
        return paths[a]+[(a,i,1)]+[(x,j,-s) for x,j,s in paths[b][::-1]]
    basis=[basispath(a,i) for a,i in edges]
    # Z/4 vectors represented by low and high binary digit bitsets.
    def add(u,v):
        a,b=u;c,d=v;return a^c,b^d^(a&c)
    def neg(u):a,b=u;return a,b^a
    def twice(u):return 0,u[0]
    def power(a,path):
        lo=hi=0;b=0
        for _ in range(4):
            for x,i,s in path:
                j=idx.get((mul(b,x),i))
                if j is not None:
                    z=1<<j;hi^=(lo&z)^(z if s==-1 else 0);lo^=z
            b=mul(b,a)
        assert b==0
        return lo,hi
    # Unit-pivot rows reduced on every unit-pivot column.
    odd={};even=[];pivmask=0
    def subtract_pivot(v,j,r):
        a,b=v;bit=1<<j
        if a&bit:return add(v,r if b&bit else neg(r))
        if b&bit:return add(v,twice(r))
        return v
    def reduce_odd(v):
        z=(v[0]|v[1])&pivmask
        while z:
            bit=z&-z;j=bit.bit_length()-1
            v=subtract_pivot(v,j,odd[j]);z^=bit
        return v
    def push(v):
        nonlocal pivmask
        if v==(0,0):return
        v=reduce_odd(v);a,b=v
        if a:
            z=a&-a;j=z.bit_length()-1
            if b&z:v=neg(v)
            for k,r in odd.items():
                if (r[0]|r[1])&z:odd[k]=subtract_pivot(r,j,v)
            odd[j]=v;pivmask|=z
        elif b:even.append(b)
    def fourth_is_identity(a):return mul(mul(a,a),mul(a,a))==0
    start=monotonic();bad=[a for a in elems if fourth_is_identity(a) and not good(a)]
    # Reference fourth power and norm on every basis loop for each bad q.
    for a in bad:
        push(power(a,paths[a]))
        for path in basis:push(power(a,path))
    basis2={}
    def reduce2(x):
        while x:
            j=(x&-x).bit_length()-1
            if j not in basis2:return x
            x^=basis2[j]
        return x
    for v in even:
        a,b=reduce_odd((0,v));assert a==0
        x=reduce2(b)
        if x:basis2[(x&-x).bit_length()-1]=x
    target=power(w,[(0,d-1,1)])
    assert target[0]==0 and target[1]
    a,b=reduce_odd(target);assert a==0
    residual=reduce2(b)
    print(f'q={q} mode={mode} |T|={n} generators={d} relation_rank={m} good={sum(map(good,elems))} bad_2={len(bad)} unit_pivots={len(odd)} even_pivots={len(basis2)} C4_factors={m-len(odd)-len(basis2)} survives={bool(residual)} residual_hex={residual:x} seconds={monotonic()-start:.3f}',flush=True)
    return bool(residual)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--mode',choices=['small','one-column','two-columns','full','s3'],default='small')
    a=p.parse_args()
    run(2 if a.mode in ('small','s3') else 4,a.mode)
