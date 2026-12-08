from itertools import product
from collections import deque

def mul(a,b):
    z=0
    while b:
        if b&1: z^=a
        b>>=1; a<<=1
        if a&4: a^=7
    return z

def unpack(w): return tuple((w>>(2*i))&3 for i in range(4))
def pack(v): return sum(x<<(2*i) for i,x in enumerate(v))
def act(h,w):
    a,b,c,d=h; x,y,z,t=unpack(w)
    return pack((mul(a,x)^mul(b,y),mul(c,x)^mul(d,y),mul(a,z)^mul(b,t),mul(c,z)^mul(d,t)))
def trace(a): return a^mul(a,a)
def det_cross(w,v):
    a,b,_,_=unpack(w); _,_,c,d=unpack(v)
    return trace(mul(a,d)^mul(b,c))
S=(1,1,0,1); T=(0,2,3,1)
s=tuple(act(S,w) for w in range(256)); t=tuple(act(T,w) for w in range(256))
assert all(s[s[w]]==w and t[t[t[w]]]==w for w in range(256))
assert all(t[w]!=w for w in range(1,256))
assert all(det_cross(s[w],s[v])==det_cross(w,v)==det_cross(t[w],t[v]) for w in range(256) for v in range(256))

def dot(mask,w): return (mask&w).bit_count()&1

def add_basis(basis,row):
    while row:
        i=row.bit_length()-1
        if i in basis: row^=basis[i]
        else: basis[i]=row; return True
    return False

def reduces(basis,row):
    while row:
        i=row.bit_length()-1
        if i not in basis:return False
        row^=basis[i]
    return True

pmul=[[ (w^v) | (((c^d^det_cross(w,v)))<<8) for d in range(2) for v in range(256)] for c in range(2) for w in range(256)]

def permute_bits(row,perm):
    z=0
    while row:
        low=row&-row; i=low.bit_length()-1; row^=low; z^=1<<perm[i]
    return z

def compute(mask,eps):
    sp=tuple(s[p&255]|(((p>>8)^dot(mask,p&255))<<8) for p in range(512))
    tp=tuple(t[p&255]|((p>>8)<<8) for p in range(512))
    assert all(sp[sp[p]]==p and tp[tp[tp[p]]]==p for p in range(512))
    st=tuple(sp[tp[p]] for p in range(512))
    assert all(st[st[st[st[st[p]]]]]==p for p in range(512))
    local={}; count=0
    for p in range(512):
        w=p&255
        if s[w]==w: continue
        b2=pmul[p][sp[p]]^(eps<<8)
        assert b2&255 and pmul[b2][b2]==0
        seen=set()
        for x in range(512):
            x2=pmul[b2][x]
            if x in seen: continue
            seen.update((x,x2))
            bx=pmul[p][sp[x]]
            bx3=pmul[p][sp[x2]]
            row=(1<<x)^(1<<x2)^(1<<(512+bx))^(1<<(512+bx3))
            add_basis(local,row); count+=1
    global_b={}; queue=deque()
    for i,r in local.items():
        if i<512 and add_basis(global_b,r):queue.append(r)
    initial=len(global_b)
    target=1^(1<<256)
    while queue and not reduces(global_b,target):
        r=queue.popleft()
        for perm in (sp,tp):
            z=permute_bits(r,perm)
            if add_basis(global_b,z):queue.append(z)
    return len(local),initial,len(global_b),reduces(global_b,target),count

if __name__=='__main__':
    masks=[m for m in range(256) if all(dot(m,s[w])==dot(m,w) for w in range(256))]
    assert len(masks)==16
    for m,e in product(masks,range(2)):
        print(m,e,*compute(m,e),flush=True)
