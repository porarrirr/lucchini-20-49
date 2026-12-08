from trace_twist_binary import *

def add(a,b):
    l,h=a; r,s=b
    return l^r,h^s^(l&r)
def neg(a):
    l,h=a;return l,h^l
def twice(a):return 0,a[0]

def insert(B,a):
    changed=False
    pending=[a]
    while pending:
        a=pending.pop()
        while a[0] or a[1]:
            l,h=a;i=(l|h).bit_length()-1
            if i not in B:
                if l>>i&1:
                    if h>>i&1:a=neg(a)
                pending.append(twice(a))
                B[i]=a;changed=True;break
            b=B[i];unit=bool(b[0]>>i&1);odd=bool(l>>i&1)
            if unit:
                if odd:a=add(a,b if h>>i&1 else neg(b))
                else:a=add(a,twice(b))
            elif odd:
                if h>>i&1:a=neg(a)
                B[i]=a;changed=True
                pending.append(twice(a))
                a=add(b,twice(a))
            else:a=add(a,b)
    return changed

def member(B,a):
    while a[0] or a[1]:
        l,h=a;i=(l|h).bit_length()-1
        b=B.get(i)
        if b is None:return False
        if b[0]>>i&1:
            if l>>i&1:a=add(a,b if h>>i&1 else neg(b))
            else:a=add(a,twice(b))
        elif l>>i&1:return False
        else:a=add(a,b)
    return True

def run(eps):
    sp=tuple(s[p&255]|(p&256) for p in range(512));tp=tuple(t[p&255]|(p&256) for p in range(512))
    local={};rows=0
    for p in range(512):
        if s[p&255]==p&255:continue
        b2=pmul[p][sp[p]]^(eps<<8)
        assert b2&255 and pmul[b2][b2]==0
        seen=set()
        for x in range(512):
            x2=pmul[b2][x]
            if x in seen:continue
            seen.update((x,x2))
            bx=pmul[p][sp[x]];bx3=pmul[p][sp[x2]]
            insert(local,((1<<x)^(1<<x2)^(1<<(512+bx))^(1<<(512+bx3)),0));rows+=1
    glob={}
    for i,r in local.items():
        if i<512:insert(glob,r)
    target=(1|(1<<256),1<<256)
    initial=len(glob);passes=0
    while not member(glob,target):
        old=tuple(sorted(glob.items()));passes+=1
        for _,r in old:
            for perm in (sp,tp):insert(glob,tuple(permute_bits(a,perm) for a in r))
        if tuple(sorted(glob.items()))==old:break
    assert member(glob,target)
    print(eps,rows,len(local),initial,len(glob),passes,'PASS',flush=True)

if __name__=='__main__':
    # Exhaustive small module comparisons validate both unit and nonunit pivots.
    import random
    rng=random.Random(2049)
    for d in range(1,5):
        def enc(v):return sum((x&1)<<i for i,x in enumerate(v)),sum((x>>1)<<i for i,x in enumerate(v))
        allv=list(product(range(4),repeat=d))
        for _ in range(100):
            rs=[rng.choice(allv) for _ in range(4)]; B={}
            for r in rs:insert(B,enc(r))
            span={tuple(sum(c*r[i] for c,r in zip(cs,rs))%4 for i in range(d)) for cs in product(range(4),repeat=4)}
            assert all(member(B,enc(v))==(v in span) for v in allv)
    print('400 exhaustive span controls PASS',flush=True)
    for e in range(2):run(e)
