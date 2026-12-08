"""Global induced abelian-kernel test for Q=(F4^2)^2 ⋊ SL2(F4).
Uses local universal module from crown_sylow_fast.py. Exact integer arithmetic.
"""
import itertools, time, functools
from collections import deque
import crown_sylow_mod4 as m
import crown_sylow_fast as f
M=m.M

def support(v):
    while v:
        b=v&-v;yield b.bit_length()-1;v^=b

class Local:
    def __init__(self):
        t=time.monotonic();sp=f.ModuleSpan();self.sp=sp
        for s in m.S:
            for e in m.ix:
                g,j=divmod(e,m.d)
                sp.eadd(m.translated_cycle(s,g,j)[0]^m.translated_cycle(0,g,j)[0])
        bad=[q for q in range(m.N) if not m.good(q)]
        for q in bad:
            if q and m.prod(q,q)==0:
                _,a=m.path(0,m.word[q]*4);sp.eadd(a[1])
        order4=[q for q in bad if m.prod(q,q)!=0];remaining=set(order4);reps=[]
        while remaining:
            q=min(remaining);reps.append(q)
            remaining-={m.prod(m.prod(g,q),m.prod(m.prod(g,g),g)) for g in range(m.N)}
        for q in reps:
            _,a=f.fullpath(0,m.word[q]*4);sp.submit(a);sp.close()
        for q in reps:
            qs=[0,q,m.prod(q,q),m.prod(m.prod(q,q),q)]
            free=[e for e,c in m.ix.items() if c not in sp.odd]
            for e in free:
                g,j=divmod(e,m.d);a=(0,0)
                for b in qs:a=m.add(a,f.cyc(b,g,j))
                sp.submit(a)
            sp.close()
        print('LOCAL',sp.status(),'time',time.monotonic()-t,flush=True)
        assert len(sp.odd)==4764 and len(sp.even)==5115
        self.free=[c for c in range(m.D) if c not in sp.odd];self.n=len(self.free)
        index={c:i for i,c in enumerate(self.free)}
        self.bin=[]
        for i in range(m.D):
            if i in index:v=1<<index[i]
            else:
                v=0
                for j in support(sp.odd[i][0]^(1<<i)):v^=self.bin[j]
            self.bin.append(v)
        self.proj=[]
        for i in range(m.D):
            if i in index:a=(1<<index[i],0)
            else:
                l,h=sp.odd[i];a=(0,self.bproj(h))
                for j in support(l^(1<<i)):a=m.add(a,self.proj[j])
                a=m.neg(a)
            self.proj.append(a)
        self.even=m.Span()
        for v in sp.even.values():self.even.eadd(self.bproj(v))
        assert len(self.even.even)==self.n-6
        edge_by_c={c:e for e,c in m.ix.items()}
        self.basis=[divmod(edge_by_c[c],m.d) for c in self.free]
        for a in sp.odd.values():assert self.project(a)==(0,0)
        _,a=m.path(0,m.word[65]*4);b=self.project(a);assert b[0]==0 and not self.even.contains_even(b[1])
        print('LOCAL projected',self.n,'even rank',len(self.even.even),'time',time.monotonic()-t,flush=True)
    def bproj(self,v):
        r=0
        for j in support(v):r^=self.bin[j]
        return r
    def project(self,a):
        l,h=a;r=(0,self.bproj(h))
        for j in support(l):r=m.add(r,self.proj[j])
        return r
    @functools.lru_cache(maxsize=None)
    def col(self,p,j):
        if p==0:return 1<<j,0
        g,i=self.basis[j]
        return self.project(m.translated_cycle(p,g,i))
    def apply(self,p,a):
        if p==0:return a
        l,h=a;r=(0,0)
        for j in support(l):r=m.add(r,self.col(p,j))
        for j in support(h):r=(r[0],r[1]^self.col(p,j)[0])
        return r
    def loop(self,labels):
        w=tuple(j for p in labels for j in m.word[p]);end,a=m.path(0,w);assert end==0
        return self.project(a)

H=[(a,b,c,d) for a,b,c,d in itertools.product(range(4),repeat=4) if M[a][d]^M[b][c]==1]
I=H.index((1,0,0,1));assert len(H)==60
hprod=[[H.index((M[a][e]^M[b][g],M[a][f]^M[b][h],M[c][e]^M[d][g],M[c][f]^M[d][h])) for e,f,g,h in H] for a,b,c,d in H]
hinv=[H.index((d,b,c,a)) for a,b,c,d in H]
ha=[]
for a,b,c,d in H:
    vals=[]
    for w in range(256):
        x,y,z,t=(w>>(2*i)&3 for i in range(4))
        vals.append((M[a][x]^M[b][y])|((M[c][x]^M[d][y])<<2)|((M[a][z]^M[b][t])<<4)|((M[c][z]^M[d][t])<<6))
    ha.append(vals)
Qn=60*256
idx=[I]+[i for i in range(60) if i!=I];rev={v:i for i,v in enumerate(idx)}
A=[[ha[i][w] for w in range(256)] for i in idx]
P=[[rev[hprod[i][j]] for j in idx] for i in idx]
Inv=[rev[hinv[i]] for i in idx]
def prod(a,b):return (P[a>>8][b>>8]<<8)|((a&255)^A[a>>8][b&255])
def inv(a):return (Inv[a>>8]<<8)|A[Inv[a>>8]][a&255]
T={rev[H.index((1,t,0,1))]:t for t in range(4)}
def local(q):return (T[q>>8]<<8)|(q&255)
def embed(p):return (next(h for h,t in T.items() if t==p>>8)<<8)|(p&255)
reps=[];cos={}
for h in range(60):
    if h in cos:continue
    i=len(reps);reps.append(h)
    for u,t in T.items():cos[P[u][h]]=i
assert len(reps)==15
@functools.lru_cache(maxsize=None)
def labels(q):
    L=[];perm=[]
    for h in reps:
        r=prod(h<<8,q);j=cos[r>>8];p=prod(r,Inv[reps[j]]<<8)
        L.append(local(p));perm.append(j)
    return tuple(L),tuple(perm)

GEN=[embed(p) for p in m.S]+[rev[H.index((0,1,1,1))]<<8]
seen={0};qq=deque([0])
while qq:
    g=qq.popleft()
    for s in GEN:
        a=prod(g,s)
        if a not in seen:seen.add(a);qq.append(a)
assert len(seen)==Qn

def good(q):return q<256 and m.good(q)
B=[q for q in range(Qn) if prod(prod(q,q),prod(q,q))==0 and not good(q)]
assert len(B)==3916
remaining=set(B);breps=[]
while remaining:
    q=min(remaining);breps.append(q)
    remaining-={prod(prod(g,q),inv(g)) for g in range(Qn)}
print('GLOBAL bad conjugacy reps',len(breps),'orders', {i:sum(1 for q in breps if (1 if q==0 else 2 if prod(q,q)==0 else 4)==i) for i in (1,2,4)},flush=True)

class Global(m.Span):
    def __init__(self,L):
        super().__init__();self.L=L;self.n=L.n;self.D=15*self.n;self.mask=(1<<self.n)-1;self.queue=deque()
        for i in range(15):
            for v in L.even.even.values():self.eadd(v<<(i*self.n))
    def act(self,q,a):
        l,h=a;r=(0,0);labs,per=labels(q)
        for i,(p,j) in enumerate(zip(labs,per)):
            b=(l>>(j*self.n)&self.mask,h>>(j*self.n)&self.mask)
            c=self.L.apply(p,b);r=(r[0]|(c[0]<<(i*self.n)),r[1]|(c[1]<<(i*self.n)))
        return r
    def submit(self,a):
        before=len(self.odd);self.add(a)
        if len(self.odd)>before:self.queue.append(a)
    def close(self):
        while self.queue:
            a=self.queue.popleft()
            for q in GEN:self.submit(self.act(q,a))
    def fourth(self,q):
        labs,per=labels(q);r=(0,0)
        for i in range(15):
            j=i;w=[]
            for _ in range(4):w.append(labs[j]);j=per[j]
            assert j==i
            a=self.L.loop(w);r=(r[0]|(a[0]<<(i*self.n)),r[1]|(a[1]<<(i*self.n)))
        return r
    def norm_col(self,q,i,j):
        r=(1<<(i*self.n+j),0);a=r
        for _ in range(3):a=self.act(q,a);r=m.add(r,a)
        return r

def main():
    t=time.monotonic();L=Local();sp=Global(L)
    a=sp.fourth(65);assert a[0]==0;target=a[1]
    print('global start',sp.status(),'good target killed',sp.contains_even(target),flush=True)
    involgens=[q for q in B if q and prod(q,q)==0]
    gens=[];seen={0}
    for q in involgens:
        if q in seen:continue
        gens.append(q);queue=deque(seen)
        while queue:
            g=queue.popleft()
            for s in gens:
                a=prod(g,s)
                if a not in seen:seen.add(a);queue.append(a)
        if len(seen)==Qn:break
    assert len(seen)==Qn
    print('bad involution generators',gens,flush=True)
    evfree=[j for j in range(L.n) if j not in L.even.even]
    assert len(evfree)==6
    for q in GEN:
        for i in range(15):
            for j in evfree:
                v=1<<(i*L.n+j);a=sp.act(q,(0,v));assert a[0]==0;sp.eadd(v^a[1])
    print('after coinvariants',sp.status(),'target killed',sp.contains_even(target),flush=True)
    for i,q in enumerate(breps):
        a=sp.fourth(q);sp.submit(a);sp.close()
        print('global loops',i+1,q,sp.status(),'target killed',sp.contains_even(target),'time',time.monotonic()-t,flush=True)
        if sp.contains_even(target):print('GLOBAL TARGET KILLED',flush=True);return
    for k,q in enumerate(breps):
        if prod(q,q)==0:continue
        free=[j for j in range(sp.D) if j not in sp.odd]
        for j in free:
            i,c=divmod(j,L.n);sp.submit(sp.norm_col(q,i,c))
        sp.close()
        print('global norms',k+1,q,sp.status(),'target killed',sp.contains_even(target),'time',time.monotonic()-t,flush=True)
        if sp.contains_even(target):print('GLOBAL TARGET KILLED',flush=True);return
    print('GLOBAL FINAL',sp.status(),'target killed',sp.contains_even(target),'time',time.monotonic()-t,flush=True)
    raise AssertionError('Expected membership was not reproduced')
if __name__=='__main__':main()
