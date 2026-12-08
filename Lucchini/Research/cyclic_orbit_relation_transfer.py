#!/usr/bin/env python3
"""Exact mod-4 relation-cover test via cyclic orbit graphs."""
import argparse
from collections import deque
from time import monotonic

def run(q):
    bits=q.bit_length()-1; mask=q-1; wm=q**4-1; n=q**5
    def fm(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1;a<<=1
            if a&q:a^=(3 if q==2 else 7)
        return r
    f=[[fm(a,b) for b in range(q)] for a in range(q)]
    def enc(a,b,c,d,h=0):return a|(b<<bits)|(c<<(2*bits))|(d<<(3*bits))|(h<<(4*bits))
    def mul(g,k):
        w,h=g&wm,g>>(4*bits);v,j=k&wm,k>>(4*bits)
        return w^v^f[h][(v>>bits)&mask]^(f[h][(v>>(3*bits))&mask]<<(2*bits))^((h^j)<<(4*bits))
    def good(g):
        if g>wm:return False
        a,b,c,d=[(g>>(i*bits))&mask for i in range(4)]
        return f[a][d]!=f[b][c]
    gens=[enc(0,b,0,0) for b in (1,2) if b<q]+[enc(0,0,0,b) for b in (1,2) if b<q]+[enc(0,0,0,0,b) for b in (1,2) if b<q]
    w=enc(1,0,0,1);gens.append(w);d=len(gens)
    adj=[[mul(g,s) for s in gens] for g in range(n)]
    tree=set();seen={0};todo=deque([0])
    while todo:
        g=todo.popleft()
        for i,b in enumerate(adj[g]):
            if b not in seen:seen.add(b);todo.append(b);tree.add((g,i))
    assert len(seen)==n
    edge=[[0]*d for _ in range(n)];m=0
    for g in range(n):
        for i in range(d):
            if (g,i) not in tree:edge[g][i]=1<<m;m+=1
    target=edge[w][-1];assert target and adj[w][-1]==0 and (0,d-1) in tree
    odd={};binary={};rows=0
    def add(u,v):
        a,b=u;c,e=v;return a^c,b^e^(a&c)
    def neg(u):return u[0],u[1]^u[0]
    def binpush(v):
        while v:
            j=v.bit_length()-1
            if j not in binary:binary[j]=v;return
            v^=binary[j]
    def binreduce(v):
        while v:
            j=v.bit_length()-1
            if j not in binary:return v
            v^=binary[j]
        return 0
    def push(a,b):
        nonlocal rows
        rows+=1
        while a:
            j=a.bit_length()-1
            if j not in odd:
                if (b>>j)&1:b^=a
                odd[j]=(a,b);binpush(a);return
            c,e=odd[j]
            if not ((b>>j)&1):e^=c
            b^=e^(a&c);a^=c
        binpush(b)
    groups={}
    for a in range(1,n):
        if good(a):continue
        sq=mul(a,a)
        cyc=tuple(sorted({0,a,sq,mul(sq,a)}))
        assert len(cyc) in (2,4)
        groups[cyc]=len(cyc)
    def character():
        residual=binreduce(target)
        if not residual:return None
        u=1<<(residual.bit_length()-1)
        for j,a in sorted(binary.items()):
            if (a&u).bit_count()&1:u^=1<<j
        assert (u&target).bit_count()&1
        v=0
        for j,(a,b) in sorted(odd.items()):
            assert not ((u&a).bit_count()&1)
            if (((u&a).bit_count()//2+(u&b).bit_count()+(v&a).bit_count())&1):v^=1<<j
        return u,v
    start=monotonic();done=0;passes=0;tested=0
    while True:
        passes+=1;changed=0
        for cyc,k in sorted(groups.items(),key=lambda x:-x[1]):
            char=character()
            if char is None:
                print(f'q={q} n={n} m={m} pass={passes} groups={done} tested={tested} rows={rows} odd={len(odd)} binary={len(binary)} survives=False seconds={monotonic()-start:.3f}',flush=True);return False
            u,v=char
            orb=[-1]*n;members=[]
            for g in range(n):
                if orb[g]>=0:continue
                s=[mul(a,g) for a in cyc];idx=len(members);members.append(s)
                for b in s:orb[b]=idx
            r=len(members);paths=[None]*r;paths[0]=(0,0);todo=deque([0])
            while todo:
                h=todo.popleft();rep=members[h][0]
                for i,b in enumerate(adj[rep]):
                    dest=orb[b];e=0
                    for g in members[h]:e|=edge[g][i]
                    p=add(paths[h],(e,0))
                    if paths[dest] is None:paths[dest]=p;todo.append(dest);continue
                    a,z=add(p,neg(paths[dest]));tested+=1
                    if k==2:
                        if (a&u).bit_count()&1:binpush(a);rows+=1;changed+=1
                    elif ((a&u).bit_count()+2*((z&u).bit_count()+(a&v).bit_count()))%4:
                        push(a,z);changed+=1
            done+=1
            if done%25==0:print(f'pass={passes} progress={done} tested={tested} rows={rows} odd={len(odd)} binary={len(binary)} seconds={monotonic()-start:.2f}',flush=True)
        if not changed:
            print(f'q={q} n={n} m={m} groups={len(groups)} passes={passes} tested={tested} rows={rows} survives=True seconds={monotonic()-start:.3f}',flush=True)
            print(f'character_low={u:x} character_high={v:x}',flush=True);return True
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--q',type=int,choices=[2,4],default=4);run(p.parse_args().q)
