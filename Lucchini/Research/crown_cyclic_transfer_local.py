#!/usr/bin/env python3
"""Local cyclic transfer calculations over GF(2) or GF(4)."""
from time import monotonic
import argparse

def run(q=4, mode='full'):
    bits=q.bit_length()-1; mask=q-1; wm=(1<<(4*bits))-1
    def fm(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1;a<<=1
            if a&q:a^=(3 if q==2 else 7)
        return r
    def enc(a,b,c,d,h=0):return a|(b<<bits)|(c<<(2*bits))|(d<<(3*bits))|(h<<(4*bits))
    def mul(g,k):
        w,h=g&wm,g>>(4*bits); v,j=k&wm,k>>(4*bits)
        return w^v^fm(h,(v>>bits)&mask)^(fm(h,(v>>(3*bits))&mask)<<(2*bits))^((h^j)<<(4*bits))
    def good(g):
        if g>>(4*bits):return False
        a,b,c,d=[(g>>(i*bits))&mask for i in range(4)]
        return fm(a,d)!=fm(b,c)
    w=enc(1,0,0,1)
    if mode=='small':gens=[enc(0,1,0,0),enc(0,0,0,1),enc(0,0,0,0,1),w]
    elif mode=='two-columns':gens=[enc(0,1,0,0),enc(0,0,0,1),enc(0,0,0,0,1),enc(0,0,0,0,2),w]
    else:gens=[enc(0,1,0,0),enc(0,2,0,0),enc(0,0,0,2),enc(0,0,0,0,1),enc(0,0,0,0,2),w]
    d=len(gens); elems=[0]; seen={0}
    for a in elems:
        for g in gens:
            b=mul(a,g)
            if b not in seen:seen.add(b);elems.append(b)
    n=len(elems); ix={a:i for i,a in enumerate(elems)}
    nxt=[[ix[mul(a,g)] for g in gens] for a in elems]
    visited={0}; queue=[0]; tree0=set()
    for i in queue:
        for k,j in enumerate(nxt[i]):
            if j not in visited:visited.add(j);queue.append(j);tree0.add(i*d+k)
    images=[]; rank=0
    for e in range(n*d):
        if e in tree0:images.append((0,0))
        else:images.append((1<<rank,0));rank+=1
    c4=(1<<rank)-1; c2=0;count=0;unit=0;torsion=0
    def add(v,w):
        a,b=v;c,e=w;return a^c,(b^e^(a&c))&c4
    def neg(v):a,b=v;return a,b^(a&c4)
    def twice(v):return 0,v[0]&c4
    def transform(v,bit,repl):
        a,b=v
        coeff=bool(a&bit)+2*bool(b&bit)
        if not coeff:return v
        a&=~bit;b&=~bit
        r,s=repl
        if coeff==2:r,s=0,r&c4
        elif coeff==3:s^=r&c4
        return a^r,(b^s^(a&r))&c4
    def impose(row,rows,start):
        nonlocal c4,c2,unit,torsion
        a,b=row
        if not (a|b):return
        if a&c4:
            bit=(a&c4)&-(a&c4)
            if b&bit:a,b=neg((a,b))
            repl=neg((a^bit,b));c4^=bit;unit+=1
        elif a&c2:
            bit=(a&c2)&-(a&c2);repl=(a^bit,b);c2^=bit
        else:
            assert b and not a
            bit=b&-b
            repl=(b,b^bit);c4^=bit;c2|=bit;torsion+=1
        for i,(x,y) in enumerate(images):
            if (x|y)&bit:images[i]=transform((x,y),bit,repl)
        for i in range(start,len(rows)):
            x,y=rows[i]
            if (x|y)&bit:rows[i]=transform((x,y),bit,repl)
    def target_survives():return bool(twice(add(images[d-1],images[ix[w]*d+d-1]))[1])
    subgroups=[];subseen=set()
    for a in elems[1:]:
        if good(a):continue
        orb=[0,a];b=mul(a,a)
        if b:orb.extend([b,mul(b,a)])
        key=tuple(sorted(orb))
        if key not in subseen:subseen.add(key);subgroups.append(orb)
    subgroups.sort(key=len,reverse=True)
    start=monotonic()
    for s,orb in enumerate(subgroups):
        cos=[-1]*n;members=[];reps=[]
        for i,a in enumerate(elems):
            if cos[i]>=0:continue
            ids=[ix[mul(h,a)] for h in orb];ci=len(members);members.append(ids);reps.append(i)
            for j in ids:assert cos[j]<0;cos[j]=ci
        m=len(reps); assert m*len(orb)==n
        def orbit_edge(ids,k):
            v=(0,0)
            for j in ids:v=add(v,images[j*d+k])
            return v
        ed=[[orbit_edge(ids,k) for k in range(d)] for ids in members]
        paths=[None]*m; paths[0]=(0,0); todo=[0]; tree=set()
        for i in todo:
            for k,j in enumerate(nxt[reps[i]]):
                v=cos[j]
                if paths[v] is None:paths[v]=add(paths[i],ed[i][k]);todo.append(v);tree.add((i,k))
        assert len(todo)==m
        rows=[]
        for i in range(m):
            for k,j in enumerate(nxt[reps[i]]):
                if (i,k) in tree:continue
                v=add(add(paths[i],ed[i][k]),neg(paths[cos[j]]))
                if len(orb)==2:v=twice(v)
                if v!=(0,0):rows.append(v)
                count+=1
        for i,v in enumerate(rows):impose(v,rows,i+1)
        if s%10==0 or s+1==len(subgroups) or not target_survives():
            print(f'{mode} q={q} n={n} d={d} subgroup={s+1}/{len(subgroups)} rows={count} rank={rank} C4={c4.bit_count()} C2={c2.bit_count()} survives={target_survives()} seconds={monotonic()-start:.2f}',flush=True)
        if not target_survives():return False
    return True
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--mode',default='full',choices=['small','two-columns','full']);a=p.parse_args();run(2 if a.mode=='small' else 4,a.mode)
