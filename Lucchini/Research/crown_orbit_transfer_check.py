#!/usr/bin/env python3
"""Exact orbit-graph transfer elimination, refs #19/#20. Not Lean-verified."""
import argparse
import random
import time
import itertools

def run(mode, limit, seed, use_dual=False):
    def fm(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1;a<<=1
            if a&4:a^=7
        return r
    mul4=[[fm(a,b) for b in range(4)] for a in range(4)]
    def det(a):return mul4[a[0]][a[3]]^mul4[a[1]][a[2]]
    def mm(a,b):return tuple(mul4[a[i//2*2]][b[i%2]]^mul4[a[i//2*2+1]][b[2+i%2]] for i in range(4))
    ident=(1,0,0,1)
    mats=[ident]+[a for a in itertools.product(range(4),repeat=4) if det(a)==1 and a!=ident]
    if mode=='full':mats=[(1,c,0,1) for c in range(4)]
    if mode=='s3':mats=[a for a in mats if max(a)<=1]
    if mode=='a4':mats=[a for a in mats if a[2]==0]
    mi={a:i for i,a in enumerate(mats)}
    hmul=[[mi[mm(a,b)] for b in mats] for a in mats]
    def act(a,x):
        u,v=x&3,x>>2
        return (mul4[a[0]][u]^mul4[a[1]][v])|((mul4[a[2]][u]^mul4[a[3]][v])<<2)
    acts=[[act(a,w&15)|(act(a,w>>4)<<4) for w in range(256)] for a in mats]
    def mul(a,b):
        h,j=a>>8,b>>8
        return ((a&255)^acts[h][b&255])|(hmul[h][j]<<8)
    n=256*len(mats);w=1|(4<<4)
    def good(a):return a<256 and det(tuple((a>>(2*i))&3 for i in range(4)))!=0
    if mode=='full':gens=[4,8,64,128,256,512,w]
    elif mode in ('s3','a4'):
        hs={0};gg=[]
        for j in range(1,len(mats)):
            if j in hs:continue
            gg.append(j);hs={0};qq=[0]
            for x in qq:
                for y in gg:
                    z=hmul[x][y]
                    if z not in hs:hs.add(z);qq.append(z)
            if len(hs)==len(mats):break
        gens=[j<<8 for j in gg]+[w]
        vs={0}
        for v in [w,1,2,4,8,16,32,64,128]:
            if v in vs:continue
            if v!=w:gens.append(v)
            for a in range(len(mats)):
                u=acts[a][v];vs|={x^u for x in vs}
        assert len(vs)==256
        gens.remove(w);gens.append(w)
    else:
        def ordh(a):
            b=a;i=1
            while b:b=hmul[b][a];i+=1
            return i
        for a in range(1,60):
            if ordh(a)!=3:continue
            for b in range(1,60):
                if ordh(b)!=5:continue
                s={0};queue=[0]
                for x in queue:
                    for y in (a,b):
                        z=hmul[x][y]
                        if z not in s:s.add(z);queue.append(z)
                if len(s)==60:break
            else:continue
            break
        gens=[a<<8,b<<8,w]
    d=len(gens);rt=[[mul(x,g) for g in gens] for x in range(n)]
    ix=[[-2]*d for _ in range(n)];seen={0};queue=[0]
    for x in queue:
        for j,y in enumerate(rt[x]):
            if y not in seen:seen.add(y);queue.append(y);ix[x][j]=-1
    assert len(seen)==n
    m=0
    for x in range(n):
        for j in range(d):
            if ix[x][j]==-2:ix[x][j]=m;m+=1
    assert m==1+(d-1)*n
    def add(u,v):a,b=u;c,d=v;return a^c,b^d^(a&c)
    def neg(u):a,b=u;return a,b^a
    odd={};even={}
    def reduce2(b):
        while b:
            k=(b&-b).bit_length()-1
            if k not in even:return b
            b^=even[k]
        return b
    def push2(b):
        b=reduce2(b)
        if b:even[(b&-b).bit_length()-1]=b
    def push(v):
        a,b=v
        while a:
            bit=a&-a;k=bit.bit_length()-1
            if k not in odd:
                if b&bit:b^=a
                odd[k]=(a,b);push2(a);return
            c,e=odd[k];a,b=add((a,b),(c,e if b&bit else e^c))
        push2(b)
    target=0
    for x in (0,w):
        k=ix[x][-1]
        if k>=0:target^=1<<k
    assert target
    bad4=[];bad2=[]
    for q in range(1,n):
        s=mul(q,q)
        if not s and not good(q):bad2.append(q)
        elif s and mul(s,s)==0:bad4.append(q)
    rng=random.Random(seed);rng.shuffle(bad4);rng.shuffle(bad2)
    def dual():
        # Character to Z/4 separating the even target from current span.
        rem=reduce2(target)
        if not rem:return None
        c=rem&-rem
        for k,b in sorted(even.items(),reverse=True):
            if (b&c).bit_count()%2:c^=1<<k
        assert (c&target).bit_count()%2==1
        d=0
        for k,(a,b) in sorted(odd.items(),reverse=True):
            x=(a&c).bit_count();assert x%2==0
            if (x//2+(b&c).bit_count()+(a&d).bit_count())%2:d^=1<<k
        return c,d
    def process(q,order,f=None):
        orb=[-1]*n;reps=[];members=[]
        for x in range(n):
            if orb[x]>=0:continue
            i=len(reps);reps.append(x);ys=[x]
            for _ in range(order-1):ys.append(mul(q,ys[-1]))
            assert len(set(ys))==order
            for y in ys:orb[y]=i
            members.append(ys)
        def edge(i,j):
            a=0
            for x in members[i]:
                k=ix[x][j]
                if k>=0:a|=1<<k
            return a
        r=len(reps);path=[None]*r;path[0]=(0,0);queue=[0]
        for i in queue:
            for j,y in enumerate(rt[reps[i]]):
                k=orb[y];v=add(path[i],(edge(i,j),0))
                if path[k] is None:path[k]=v;queue.append(k)
                elif order==4:
                    a,b=add(v,neg(path[k]))
                    if f is None or ((a&f[0]).bit_count()+2*((b&f[0]).bit_count()+(a&f[1]).bit_count()))%4:push((a,b))
                else:
                    a=v[0]^path[k][0]
                    if f is None or (a&f[0]).bit_count()%2:push2(a)
        assert len(queue)==r
    print('mode',mode,'n',n,'gens',gens,'rank',m,'bad4',len(bad4),'bad2',len(bad2),flush=True)
    start=time.monotonic();count=0
    seq=[x for pair in itertools.zip_longest([(q,4) for q in bad4],[(q,2) for q in bad2]) for x in pair if x]
    for q,order in seq:
        process(q,order);count+=1
        killed=not reduce2(target)
        if count<=10 or count%10==0 or killed:print('count',count,'q',q,'order',order,'odd',len(odd),'even',len(even),'killed',killed,'sec',round(time.monotonic()-start,2),flush=True)
        if killed:break
        if (limit or (6 if use_dual else 0)) and count>=(limit or 6):break
    if use_dual and reduce2(target):
        for sweep in range(100):
            changed=0;f=dual()
            for i,(q,order) in enumerate(seq):
                old=(len(odd),len(even));process(q,order,f)
                new=(len(odd),len(even))
                if new!=old:
                    changed+=1;f=dual()
                    print('sweep',sweep,'qindex',i,'q',q,'odd',new[0],'even',new[1],'killed',f is None,'sec',round(time.monotonic()-start,2),flush=True)
                    if f is None:break
                elif i%100==0:print('scan',sweep,i,'sec',round(time.monotonic()-start,2),flush=True)
            if f is None:print('KILLED',flush=True);return
            if not changed:
                print('FULL SURVIVAL certificate',hex(f[0]),hex(f[1]),flush=True);return
        print('NOT DECIDED',flush=True);return
    print('DONE killed',not reduce2(target),'processed',count,'total',len(seq),'seconds',time.monotonic()-start,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--mode',choices=['full','global','s3','a4'],default='global')
    p.add_argument('--limit',type=int,default=0)
    p.add_argument('--seed',type=int,default=42)
    p.add_argument('--dual',action='store_true')
    a=p.parse_args()
    run(a.mode,a.limit,a.seed,a.dual)
