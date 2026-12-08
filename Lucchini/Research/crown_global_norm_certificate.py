"""Exact global norm algebra and local power exclusion certificate.
Run with Python 3.13.5; no external packages."""
from itertools import product
M=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
O=(0,0,0,0); I=(1,0,0,1)
def add(a,b): return tuple(x^y for x,y in zip(a,b))
def mat(a,b): return tuple(M[a[2*i]][b[j]]^M[a[2*i+1]][b[j+2]] for i in range(2) for j in range(2))
def det(a): return M[a[0]][a[3]]^M[a[1]][a[2]]
def mul(a,b):return (add(a[0],mat(a[1],b[0])),mat(a[1],b[1]))
H=[I]+[h for h in product(range(4),repeat=4) if h!=I and det(h)==1]
hi={h:i for i,h in enumerate(H)}
W=list(product(range(4),repeat=4))
E=(O,I)
def pack(w):
    a,b,c,d=w
    return 1 | (a<<1) | (b<<3) | (c<<5) | (d<<7) | (M[a][c]<<9) | ((M[a][d]^M[b][c])<<11) | (M[b][d]<<13)
def vec(q):return pack(q[0])<<(15*hi[q[1]])
def xor_sum(xs):
    r=0
    for x in xs:r^=x
    return r
# Expressions for the 15 basis elements as sums of group elements of W.
wb=[[O]]
for i in range(4):
    for a in (1,2):
        w=tuple(a if j==i else 0 for j in range(4));wb.append([O,w])
for i,j in ((0,2),(0,3),(1,3)):
    for a in (1,2):
        u=tuple(a if k==i else 0 for k in range(4));v=tuple(1 if k==j else 0 for k in range(4))
        wb.append([O,u,v,add(u,v)])
assert [xor_sum(map(pack,b)) for b in wb]==[1<<i for i in range(15)]
# All five image-line subspaces have square-zero augmentation products.
for a,b in [(1,t) for t in range(4)]+[(0,1)]:
    line=[(M[a][c],M[a][d],M[b][c],M[b][d]) for c,d in product(range(4),repeat=2)]
    for u,v in product(line,repeat=2):
        assert pack(O)^pack(u)^pack(v)^pack(add(u,v))==0
bs=[[(w,h) for w in b] for h in H for b in wb]
gens=[(I,I),(O,(0,1,1,1)),(O,(0,1,1,2))]
Q={E};queue=[E]
for q in queue:
    for g in gens:
        r=mul(q,g)
        if r not in Q:Q.add(r);queue.append(r)
assert len(Q)==15360
maps=[]
for g in gens:
    maps.extend([[xor_sum(vec(mul(g,q)) for q in b) for b in bs], [xor_sum(vec(mul(q,g)) for q in b) for b in bs]])
def act(v,images):
    r=0
    while v:
        z=v&-v;v^=z;r^=images[z.bit_length()-1]
    return r
# Check left/right maps on all group elements.
for q in queue:
    for i,g in enumerate(gens):
        assert act(vec(q),maps[2*i])==vec(mul(g,q))
        assert act(vec(q),maps[2*i+1])==vec(mul(q,g))
B={};pending=[]
def reduce(v):
    while v:
        j=v.bit_length()-1
        if j not in B:return v
        v^=B[j]
    return 0
def insert(v):
    v=reduce(v)
    if v:B[v.bit_length()-1]=v;pending.append(v)
nb=0;n4=0
for q in queue:
    q2=mul(q,q);q3=mul(q2,q);q4=mul(q2,q2)
    if q4!=E or (q[1]==I and det(q[0])):continue
    nb+=1;n4+=q2!=E
    insert(vec(E)^vec(q)^vec(q2)^vec(q3))
assert (nb,n4)==(3916,3600)
initial=len(B)
for v in pending:
    for a in maps:insert(act(v,a))
assert len(B)==818
print('Q',len(Q),'forbidden',nb,'order4',n4,'norm span',initial,'ideal rank',len(B),'quotient dimension',900-len(B))
# Average over C5, compute dimension of its right ideal.
old=B.copy();old_pending=pending[:]
g=gens[2];powers=[E]
for i in range(4):powers.append(mul(powers[-1],g))
assert mul(powers[-1],g)==E and len(set(powers))==5
for b in bs:
    insert(xor_sum(vec(mul(h,q)) for h in powers for q in b))
assert len(B)-len(old)==26
print('C5 averaged right ideal dimension',len(B)-len(old))
B=old;pending=old_pending

def rem(v):
    r=0
    while v:
        j=v.bit_length()-1
        if j in B:v^=B[j]
        else:r^=1<<j;v^=1<<j
    return r
avg=xor_sum(map(vec,powers)); eb=[rem(avg)]
# Basis: first vector augmentation 1, all others augmentation 0.
coordbasis={}
def addcoord(v,c):
    while v:
        j=v.bit_length()-1
        if j not in coordbasis:coordbasis[j]=(v,c);return True
        u,d=coordbasis[j];v^=u;c^=d
    return False
assert addcoord(eb[0],1)
for b in bs:
    v=rem(xor_sum(vec(mul(h,q)) for h in powers for q in b))
    aug=sum((v>>(15*j))&1 for j in range(60))%2
    if aug:v^=eb[0]
    if addcoord(v,1<<len(eb)):eb.append(v)
assert len(eb)==26

def coord(v):
    v=rem(v);c=0
    while v:
        j=v.bit_length()-1;u,d=coordbasis[j];v^=u;c^=d
    return c
# W basis, then two generators of the upper-unipotent T.
pgens=[]
for i in range(4):
    for a in (1,2):pgens.append((tuple(a if j==i else 0 for j in range(4)),I))
pgens += [(O,(1,1,0,1)),(O,(1,2,0,1))]
def qword(q):
    w,h=q
    assert h[0]==h[3]==1 and h[2]==0
    bits=sum(a<<(2*i) for i,a in enumerate(w))|(h[1]<<8)
    return tuple(i for i in range(10) if bits>>i&1)
def qeval(word):
    q=E
    for i in word:q=mul(q,pgens[i])
    return q
P={}
for mask in range(1024):
    word=tuple(i for i in range(10) if mask>>i&1);q=qeval(word)
    assert qword(q)==word;P[q]=word
assert len(P)==1024
pmaps=[]
for g in pgens:
    m=[xor_sum(vec(mul(q,g)) for q in b) for b in bs]
    pmaps.append([coord(act(v,m)) for v in eb])
acts={E:tuple(1<<i for i in range(26))}
for q,word in P.items():
    if not word:continue
    prev=qeval(word[:-1]);acts[q]=tuple(act(v,pmaps[word[-1]]) for v in acts[prev])
assert all(all((a[i]&1)==(i==0) for i in range(26)) for a in acts.values())
# A variable for each descending pair including squares.
pairs=[(j,i) for j in range(10) for i in range(j+1)]
ri={p:i for i,p in enumerate(pairs)}
rword={p:qword(mul(pgens[p[0]],pgens[p[1]])) for p in pairs}
# Each rewrite replaces a pair by a kernel value times the canonical word.
from functools import lru_cache
@lru_cache(None)
def collect(word,first=-1):
    terms=[];word=list(word)
    steps=0
    while True:
        if first>=0:j=first;first=-1
        else:j=next((i for i in range(len(word)-1) if word[i]>=word[i+1]),-1)
        if j<0:return tuple(word),tuple(terms)
        p=tuple(word[j:j+2]);assert p in ri
        terms.append((ri[p],qeval(word[:j])))
        word[j:j+2]=rword[p]
        steps+=1;assert steps<10000
# Z/4 row module; record provenance.
odd={};even={};original=[]
def plus(a,b):
    l,h=a;u,v=b
    return l^u,h^v^(l&u)
def neg(a):return a[0],a[1]^a[0]
def einsert(h,cert):
    while h:
        j=h.bit_length()-1
        if j in even:
            b,c=even[j];h^=b;cert=plus(cert,c)
        else:even[j]=(h,cert);return

def zinsert(l,h):
    cert=(1<<len(original),0);original.append((l,h))
    while l:
        j=l.bit_length()-1
        if j not in odd:
            odd[j]=(l,h,cert);einsert(l,(0,cert[0]));return
        a,b,c=odd[j]
        if ((h^b)>>j)&1==0:b^=a;c=neg(c)
        l,h=plus((l,h),(a,b));cert=plus(cert,c)
    einsert(h,cert)
def rows(terms):
    l=h=0;hs=[0]*25
    for rid,q,sign in terms:
        k=26*rid;bit=1<<k;ar=acts[q]
        h^=(ar[0]&~1)<<k
        if sign<0:h^=bit
        h^=l&bit;l^=bit
        for i in range(1,26):hs[i-1]^=ar[i]<<k
    return [(l,h)]+[(0,h) for h in hs]
def impose(terms):
    for l,h in rows(terms):zinsert(l,h)
def signed(t,s):return [(i,q,s) for i,q in t]
# Every descending triple, including repeated generators.
for k in range(10):
    for j in range(k+1):
        for i in range(j+1):
            a,u=collect((k,j,i),0);b,v=collect((k,j,i),1)
            assert a==b
            impose(signed(u,1)+signed(v,-1))
print('P triple overlaps',len(odd),len(even),flush=True)
# All forbidden powers of canonical lifts.
for q,w in P.items():
    if q[1]==I and det(q[0]):continue
    a,u=collect(w*4);assert not a
    impose(signed(u,1))
print('P forbidden constraints',len(odd),len(even),flush=True)
q=(I,I);a,u=collect(P[q]*4);assert not a
l,h=rows(signed(u,1))[0]
target=(l,h);cert=(0,0)
while l:
    j=l.bit_length()-1
    if j not in odd:break
    a,b,c=odd[j]
    if ((h^b)>>j)&1==0:b^=a;c=neg(c)
    l,h=plus((l,h),(a,b));cert=plus(cert,c)
while not l and h:
    j=h.bit_length()-1
    if j not in even:break
    b,c=even[j];h^=b;cert=plus(cert,c)
assert not (l or h)
# Independently check the actual relation combination by integer arithmetic.
cl,ch=neg(cert)
coeff=[((cl>>i)&1)+2*((ch>>i)&1) for i in range(len(original))]
acc=[0]*(26*len(pairs))
for c,(a,b) in zip(coeff,original):
    if not c:continue
    for j in range(len(acc)):
        acc[j]+=c*(((a>>j)&1)+2*((b>>j)&1))
assert all(v%4==((target[0]>>j)&1)+2*((target[1]>>j)&1) for j,v in enumerate(acc))
from hashlib import sha256
assert sha256(bytes(coeff)).hexdigest()=='24e4c27347cef530f48d94e589ef7ed0b65f9c3d7e3a031fc023e828afb2979a'
print('target forced zero; certificate verified:',len(original),'rows,',sum(c!=0 for c in coeff),'nonzero coefficients, sha256',sha256(bytes(coeff)).hexdigest())
