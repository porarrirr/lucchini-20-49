#!/usr/bin/env python3
"""Exact global relation-module membership via averaging over an odd-order subgroup.
A nonzero character is sufficient; the converse uses determinant rigidity.
"""
from crown_odd_transfer_group import H,hm,hinv,A,mul,inv,good,w0,h1,h2,gens,N
from time import monotonic
import argparse
from collections import Counter

def run(mode,average=5):
    split=mode=='split';nv=256 if split else N;d=1 if split else 3;ne=N if split else N*d
    if split:
        def source(e):return e&255
        def endpoint(e):return (e&255)^A[e>>8][w0]
        def vact(g,v):return (g&255)^A[g>>8][v]
        def eact(g,e):return mul(g,e)
        target=[0,w0,0,w0]
    else:
        def source(e):return e//d
        def endpoint(e):return mul(e//d,gens[e%d])
        def vact(g,v):return mul(g,v)
        def eact(g,e):return mul(g,e//d)*d+e%d
        target=[d-1,w0*d+d-1,d-1,w0*d+d-1]
    sources=[source(e) for e in range(ne)];ends=[endpoint(e) for e in range(ne)]
    jgen=(h2 if average==5 else h1)<<8
    J=[0];j=jgen
    while j:J.append(j);j=mul(j,jgen)
    assert len(J)==average
    def orbits(orb,n,action):
        ids=[-1]*n;reps=[];members=[]
        for i in range(n):
            if ids[i]>=0:continue
            a=sorted({action(g,i) for g in orb});k=len(reps);reps.append(i);members.append(a)
            for t in a:assert ids[t]<0;ids[t]=k
        return ids,reps,members
    jv,jvr,jvm=orbits(J,nv,vact);je,jer,jem=orbits(J,ne,eact)
    assert all(len(x)==average for x in jem)
    # Quotient graph Y/J. Set tree edge labels to zero (gauge).
    jout=[[] for _ in jvr]
    for i,e in enumerate(jer):jout[jv[sources[e]]].append((jv[ends[e]],i))
    tree=set();seen={0};todo=[0]
    for u in todo:
        for v,e in jout[u]:
            if v not in seen:seen.add(v);todo.append(v);tree.add(e)
    assert len(seen)==len(jvr)
    images=[];rank=0
    for e in range(len(jer)):
        if e in tree:images.append((0,0))
        else:images.append((1<<rank,0));rank+=1
    c4=(1<<rank)-1;c2=0;rows_total=0
    def add(v,w):
        a,b=v;c,e=w;return a^c,(b^e^(a&c))&c4
    def neg(v):a,b=v;return a,b^(a&c4)
    def twice(v):return 0,v[0]&c4
    def transform(v,bit,repl):
        a,b=v;coeff=bool(a&bit)+2*bool(b&bit)
        if not coeff:return v
        a&=~bit;b&=~bit;r,s=repl
        if coeff==2:r,s=0,r&c4
        elif coeff==3:s^=r&c4
        return a^r,(b^s^(a&r))&c4
    def impose(row,rows,start):
        nonlocal c4,c2
        a,b=row
        if not (a|b):return
        if a&c4:
            bit=(a&c4)&-(a&c4)
            if b&bit:a,b=neg((a,b))
            repl=neg((a^bit,b));c4^=bit
        elif a&c2:
            bit=(a&c2)&-(a&c2);repl=(a^bit,b);c2^=bit
        else:
            assert b and not a
            bit=b&-b;repl=(b,b^bit);c4^=bit;c2|=bit
        for i,(x,y) in enumerate(images):
            if (x|y)&bit:images[i]=transform((x,y),bit,repl)
        for i in range(start,len(rows)):
            x,y=rows[i]
            if (x|y)&bit:rows[i]=transform((x,y),bit,repl)
    def target_value():
        v=(0,0)
        for e in target:v=add(v,images[je[e]])
        return v
    # BAD cyclic subgroups modulo conjugation by J only.
    def cyclic_key(x):
        y=mul(x,x)
        return tuple(sorted((x,y,mul(y,x)))) if y else (x,)
    allkeys={};bad=0
    for x in range(1,N):
        y=mul(x,x)
        if mul(y,y) or good(x):continue
        bad+=1;allkeys[cyclic_key(x)]=x
    seen=set();reps=[]
    for key,x in allkeys.items():
        if key in seen:continue
        kk={cyclic_key(mul(mul(g,x),inv(g))) for g in J};assert kk<=allkeys.keys()
        seen.update(kk);y=mul(x,x);orb=[0,x] if not y else [0,x,y,mul(y,x)]
        reps.append(orb)
    assert seen==allkeys.keys();reps.sort(key=len,reverse=True)
    print('mode',mode,'J',average,'quotient vertices',len(jvr),'edges',len(jer),'rank',rank,'BAD nonidentity',bad,'BAD subgroups',len(seen),'J reps',Counter(map(len,reps)),flush=True)
    start=monotonic()
    for k,orb in enumerate(reps):
        m=len(orb);cv,cvr,cvm=orbits(orb,nv,vact)
        ce,cer,cem=orbits(orb,ne,eact)
        assert all(len(e)==m for e in cem)
        # Transfer of fundamental cycles of Y/C, pushed forward to Y/J.
        out=[[] for _ in cvr];es=[]
        for i,e in enumerate(cer):
            u,v=cv[sources[e]],cv[ends[e]];value=(0,0)
            for f in cem[i]:value=add(value,images[je[f]])
            out[u].append((v,i,value));es.append((u,v,value))
        paths=[None]*len(cvr);paths[0]=(0,0);todo=[0];tree=set()
        for u in todo:
            for v,i,value in out[u]:
                if paths[v] is None:paths[v]=add(paths[u],value);todo.append(v);tree.add(i)
        assert len(todo)==len(cvr)
        rows=[]
        for i,(u,v,value) in enumerate(es):
            if i in tree:continue
            r=add(add(paths[u],value),neg(paths[v]))
            if m==2:r=twice(r)
            rows_total+=1
            if r!=(0,0):rows.append(r)
        for i,r in enumerate(rows):impose(r,rows,i+1)
        tv=target_value()
        if k%10==0 or k+1==len(reps) or tv==(0,0):
            print('class',k+1,'/',len(reps),'rows',rows_total,'C4',c4.bit_count(),'C2',c2.bit_count(),'survives',tv!=(0,0),'seconds',round(monotonic()-start,3),flush=True)
        if tv==(0,0):return False
    tv=target_value();assert tv[0]==0 and tv[1]
    bit=tv[1]&-tv[1]
    labels=[int(bool(images[je[e]][0]&bit))+2*int(bool(images[je[e]][1]&bit)) for e in range(ne)]
    assert sum(labels[e] for e in target)%4==2
    fname=f'/tmp/{mode}-J{average}-cochain.txt'
    with open(fname,'w') as f:f.write(''.join(map(str,labels))+'\n')
    print('NONZERO CERTIFICATE',fname,'seconds',monotonic()-start,flush=True)
    return True
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--mode',choices=['split','free'],default='free');p.add_argument('--average',type=int,choices=[3,5],default=5);a=p.parse_args();run(a.mode,a.average)
