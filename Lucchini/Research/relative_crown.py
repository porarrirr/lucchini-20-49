"""Exact relative relation-module search for ASL2(4) crown extensions.

Default: verify the independent local certificate (standard library only).
--solve-local / --solve-global: construct the universal Z/4 relation quotient.
"""
from collections import deque
import argparse
import base64
import zlib
from pathlib import Path
from itertools import product

def gf(a,b):
    c=0
    while b:
        if b&1:c^=a
        a<<=1
        if a&4:a^=7
        b>>=1
    return c

def setup(q, full=False):
    if full:
        hs=[x for x in product(range(q),repeat=4) if gf(x[0],x[3])^gf(x[1],x[2])==1]
        identity=(1,0,0,1);hs.remove(identity);hs.insert(0,identity)
    else:hs=[(1,h,0,1) for h in range(q)]
    hi={h:i for i,h in enumerate(hs)}
    els=list(product(range(q),range(q),range(q),range(q),range(len(hs)))); ids={x:i for i,x in enumerate(els)}
    def mv(h,a,b):return gf(h[0],a)^gf(h[1],b),gf(h[2],a)^gf(h[3],b)
    def hm(h,k):
        a,c=mv(h,k[0],k[2]);b,d=mv(h,k[1],k[3]);return a,b,c,d
    H=len(hs);hmul=[[hi[hm(h,k)] for k in hs] for h in hs]
    acts=[]
    for h in hs:
        acts.append([((lambda u,v,w,z:((u*q+v)*q+w)*q+z)(*mv(h,a,b),*mv(h,c,d))) for a,b,c,d in product(range(q),repeat=4)])
    def mult(i,j):
        a,h=divmod(i,H);b,k=divmod(j,H);return (a^acts[h][b])*H+hmul[h][k]
    gs=[ids[(0,1,0,0,0)],ids[(0,0,0,1,0)],ids[(0,0,0,0,hi[(1,1,0,1)])]]
    if full:gs += [ids[(0,0,0,0,hi[(0,1,1,0)])]]
    if q==4:gs += [ids[(0,2,0,0,0)],ids[(0,0,0,2,0)],ids[(0,0,0,0,hi[(1,2,0,1)])]]
    if q==4 and full:gs=[ids[(1,0,0,1,0)],ids[(0,0,0,0,hi[(1,1,0,1)])],ids[(0,0,0,0,hi[(0,2,3,1)])]]
    bad=[i for i,(a,b,c,d,h) in enumerate(els) if (h and hmul[h][h]==0) or (not h and gf(a,d)==gf(b,c))]
    good=[i for i,(a,b,c,d,h) in enumerate(els) if not h and gf(a,d)!=gf(b,c)]
    return els,ids,mult,gs,bad,good

def solve(q=4,full=False, output=None):
    els,ids,mult,gs,bad,good=setup(q,full);n=len(els);d=len(gs);print('setup',q,full,n,d,len(bad),len(good),flush=True)
    paths={0:[]};tree=set();queue=deque([0]);rights=[[mult(x,g) for g in gs] for x in range(n)]
    while queue:
        x=queue.popleft()
        for j,y in enumerate(rights[x]):
            e=x*d+j
            if y not in paths:
                paths[y]=paths[x]+[e];tree.add(e);queue.append(y)
    assert len(paths)==n
    non=[e for e in range(n*d) if e not in tree];idx={e:i for i,e in enumerate(non)}
    def combine(chain,ts):
        out={}
        for t in ts:
            for e,c in chain:
                x,j=divmod(e,d);f=mult(t,x)*d+j
                out[f]=(out.get(f,0)+c)%4
        return tuple((e,c) for e,c in out.items() if c)
    def bits(chain):
        lo=hi=0
        for e,c in chain:
            if e in idx:
                b=1<<idx[e]
                if c&1:lo|=b
                if c&2:hi|=b
        return lo,hi
    def powers(x):return [0,x,mult(x,x),mult(mult(x,x),x)]
    # Mod-2 orbit generation suffices for the free Z/4 cycle module:
    # R/L=2(R/L) implies R/L=4(R/L)=0.
    gl={};pending=deque();rels=[]
    def add_binary(chain):
        l,_=bits(chain)
        while l:
            k=l.bit_length()-1
            if k not in gl:gl[k]=l;pending.append(chain);return True
            l^=gl[k]
        return False
    for e in non:
        x,j=divmod(e,d);y=rights[x][j]
        chain=combine([(f,1) for f in paths[x]+[e]]+[(f,-1) for f in paths[y]],[0])
        if add_binary(chain):
            rels.append(chain)
            while pending:
                c=pending.popleft()
                for g in gs:add_binary(combine(c,[g]))
        if len(gl)==len(non):break
    assert len(gl)==len(non)
    print('module generators',len(rels),'relation rank',len(non),flush=True)
    del gl
    # Close the actual sparse independent rows under the group action.
    odd={};even={};pending=deque();num=0
    def add2(x):
        while x:
            k=x.bit_length()-1
            if k not in even:even[k]=x;return True
            x^=even[k]
        return False
    def add(chain):
        nonlocal num
        num+=1
        l,h=bits(chain)
        while l:
            k=l.bit_length()-1
            if k not in odd:
                odd[k]=(l,h);add2(l);pending.append(chain);return
            a,b=odd[k];h^=b^a^(l&a);l^=a
        if add2(h):pending.append(chain)
    def close():
        while pending:
            c=pending.popleft()
            for g in gs:add(combine(c,[g]))
    for i,x in enumerate(bad):
        ts=powers(x)
        for c in rels:add(combine(c,ts))
        add(combine([(e,1) for e in paths[x]],ts));close()
        if i%10==0:print('bad element',i,'odd',len(odd),'even',len(even),'rows',num,flush=True)
        if len(even)==len(non):break
    print('done','odd',len(odd),'even',len(even),'rows',num,flush=True)
    def rem(h):
        while h:
            k=h.bit_length()-1
            if k not in even:return h
            h^=even[k]
        return 0
    survive=[]
    for x in good:
        l,h=bits(combine([(e,1) for e in paths[x]],powers(x)));assert l==0
        if rem(h):survive.append(x)
    print('survive',len(survive),'of',len(good),flush=True)
    if survive:
        x=survive[0];_,h=bits(combine([(e,1) for e in paths[x]],powers(x)))
        free=rem(h).bit_length()-1;f=1<<free
        for k in sorted(even):
            if (even[k]&f).bit_count()%2:f^=1<<k
        assert (f&h).bit_count()%2
        g=0
        for k,(l,h) in sorted(odd.items()):
            target=(-((f&l).bit_count()//2)-(f&h).bit_count())%2
            if (g&l).bit_count()%2!=target:g^=1<<k
        weight={e:((f>>idx[e])&1)+2*((g>>idx[e])&1) for e in non}
        cert=''.join(str(weight.get(e,0)) for e in range(n*d))
        print('witness',els[x],flush=True)
        if output:Path(output).write_text(cert+'\n',encoding='ascii')
        else:print('certificate',cert,flush=True)
    return len(survive)

LOCAL_CERT = (
    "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"
)

def verify(cert, full=False):
    els, ids, mul, gens, bad, good = setup(4, full)
    n, d = len(els), len(gens)
    assert len(cert) == n*d and set(cert) <= set("0123")
    weights = [int(c) for c in cert]
    right = [[mul(x,g) for g in gens] for x in range(n)]
    queue = deque([0]); seen = {0}; tree = []
    while queue:
        v = queue.popleft()
        for j,y in enumerate(right[v]):
            if y not in seen:
                seen.add(y); queue.append(y); tree.append((v,j,y))
    assert len(seen) == n
    # Independent certificate check: gradients and equal potentials at 1,q.
    def norm(q):
        q2=mul(q,q); q3=mul(q2,q); assert mul(q3,q)==0
        l1=[mul(q,x)*d for x in range(n)]
        l2=[mul(q2,x)*d for x in range(n)]
        l3=[mul(q3,x)*d for x in range(n)]
        return [(weights[x*d+j]+weights[l1[x]+j]+weights[l2[x]+j]+weights[l3[x]+j])%4
                for x in range(n) for j in range(d)]
    def potential(a):
        f=[0]*n
        for v,j,y in tree:f[y]=(f[v]+a[v*d+j])%4
        return f
    for q in bad:
        a=norm(q); f=potential(a)
        assert f[q]==0, ("bad power",els[q])
        assert all((f[y]-f[v]-a[v*d+j])%4==0
                   for v in range(n) for j,y in enumerate(right[v])), ("bad gradient",els[q])
    detected=[]
    for q in good:
        f=potential(norm(q))
        assert f[q] in (0,2)
        if f[q]:detected.append(els[q])
    assert detected, "no good witness"
    print("verified",n,"quotient elements;",len(bad),"forbidden norm gradients and powers;",
          len(detected),"of",len(good),"good canonical powers nonzero; witness",detected[0])
    return detected

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument("--solve-local",action="store_true")
    group.add_argument("--solve-global",action="store_true")
    group.add_argument("--verify-global",metavar="CERTIFICATE")
    parser.add_argument("--output",help="write a found certificate to this file")
    args=parser.parse_args()
    if args.solve_local or args.solve_global:
        solve(4,args.solve_global,args.output)
    elif args.verify_global:
        verify(Path(args.verify_global).read_text(encoding="ascii").strip(),True)
    else:
        verify(zlib.decompress(base64.b64decode(LOCAL_CERT)).decode("ascii"))
