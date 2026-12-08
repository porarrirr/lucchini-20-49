"""Independent streaming audit of raw #96 Cayley paths; not a membership verdict."""
import argparse
from collections import deque
from itertools import product

if not __debug__:
    raise RuntimeError("Do not disable assertions in certificate audits")

def fm(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return r

def build():
    ident=(1,0,0,1)
    h=[ident]+[v for v in product(range(4),repeat=4) if v!=ident and fm(v[0],v[3])^fm(v[1],v[2])==1]
    assert len(h)==60
    hi={v:i for i,v in enumerate(h)}
    def mm(a,b):return tuple(fm(a[2*i],b[j])^fm(a[2*i+1],b[2+j]) for i in range(2) for j in range(2))
    hm=[[hi[mm(a,b)] for b in h] for a in h]
    act=[]
    for a in h:
        line=[]
        for w in range(256):
            x,y,z,t=(w>>k&3 for k in (0,2,4,6))
            line.append((fm(a[0],x)^fm(a[1],y))|((fm(a[2],x)^fm(a[3],y))<<2)|((fm(a[0],z)^fm(a[1],t))<<4)|((fm(a[2],z)^fm(a[3],t))<<6))
        act.append(line)
    def mul(x,y):return (hm[x>>8][y>>8]<<8)|((x&255)^act[x>>8][y&255])
    def order(q):
        x=q;k=1
        while x:x=mul(x,q);k+=1
        return k
    def good(q):return q>>8==0 and (fm(q&3,q>>6&3)^fm(q>>2&3,q>>4&3))!=0
    def forbidden(q):
        s=mul(q,q);return not good(q) and mul(s,s)==0
    gens=(512,768,65)
    assert tuple(map(order,gens))==(3,5,2) and good(gens[2])
    inverse=[]
    for x in gens:
        v=0
        for _ in range(order(x)-1):v=mul(v,x)
        inverse.append(v)
    n=15360;dst=[mul(q,g) for q in range(n) for g in gens]
    seen={0};todo=deque([0]);tree=set()
    while todo:
        q=todo.popleft()
        for k in range(3):
            e=3*q+k;v=dst[e]
            if v not in seen:seen.add(v);todo.append(v);tree.add(e)
    assert len(seen)==n
    coords=[-1]*(3*n);j=0
    for e in range(3*n):
        if e not in tree:coords[e]=j;j+=1
    assert j==30721
    def value(w):
        q=0
        for s in w:q=mul(q,gens[s-1] if s>0 else inverse[-s-1])
        return q
    return coords,dst,forbidden,value

def audit(path):
    coords,dst,forbidden,value=build()
    with open(path,'r',encoding='ascii') as f:
        header=f.readline().split();assert len(header)==3 and header[0]=='CROWN96'
        n,d=map(int,header[1:]);assert n==30721 and 0<=d<=n
        labels=[];piv={}
        for _ in range(n):
            a=f.readline().split();assert len(a)==2 and a[0]=='L' and all(c in '0123456789abcdefABCDEF' for c in a[1])
            v=int(a[1],16);assert v.bit_length()<=d;labels.append(v)
            while v:
                p=v.bit_length()-1
                if p not in piv:piv[p]=v;break
                v^=piv[p]
        assert len(piv)==d,'labels not onto'
        rows=blocks=letters_count=0;partial=False
        for line in f:
            if not line.endswith('\n'):partial=True;break
            a=line.split();assert a and a[0]=='R'
            edges=list(map(int,a[1:]));assert edges and len(edges)%4==0
            letters=[];prefix=[0];start=q=None
            for s in edges:
                assert 1<=abs(s)<=len(dst)
                e=abs(s)-1;k=e%3
                u,v=(e//3,dst[e]) if s>0 else (dst[e],e//3)
                if start is None:start=q=u
                assert q==u,'discontinuous path';q=v
                letters.append(k+1 if s>0 else -k-1)
                i=coords[e];prefix.append(prefix[-1]^(labels[i] if i>=0 else 0))
            assert q==start,'nonclosed path'
            def block(a,b):
                k=(b-a)//4
                w=letters[a:a+k]
                return k>0 and b-a==4*k and w*4==letters[a:b] and forbidden(value(w)) and prefix[a]==prefix[b]
            if block(0,len(letters)):blocks+=1
            else:
                assert any(block(0,i) and block(i,len(letters)) for i in range(4,len(letters),4)),f'row {rows}: not two valid forbidden powers'
                blocks+=2
            rows+=1;letters_count+=len(letters)
    return dict(rows=rows,power_blocks=blocks,signed_edges=letters_count,label_rank=d,partial_last_line_ignored=partial,verdict='provenance audit only; span rank and target undecided')

if __name__=='__main__':
    import json
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('log');a=p.parse_args()
    print(json.dumps(audit(a.log)))
