#!/usr/bin/env python3
"""Independent scalar check of an orbit-transfer separating character."""
from collections import deque
import argparse,re,hashlib

def verify(q,low,high):
    bits=q.bit_length()-1;mask=q-1;n=q**5
    table=[[0,0],[0,1]] if q==2 else [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
    def decode(x):return tuple((x>>(bits*i))&mask for i in range(5))
    def encode(xs):return sum(v<<(bits*i) for i,v in enumerate(xs))
    def product(x,y):
        a,b,c,d,h=decode(x);e,f,g,k,j=decode(y)
        return encode((a^e^table[h][f],b^f,c^g^table[h][k],d^k,h^j))
    def good(x):
        a,b,c,d,h=decode(x);return h==0 and table[a][d]!=table[b][c]
    scalars=range(1,bits+1)
    generators=[encode(tuple(v if i==j else 0 for i in range(5))) for j in (1,3,4) for v in scalars]
    w=encode((1,0,0,1,0));generators.append(w);d=len(generators)
    adj=[[product(x,y) for y in generators] for x in range(n)]
    queue=deque([0]);visited={0};tree=set()
    while queue:
        x=queue.popleft()
        for i,y in enumerate(adj[x]):
            if y not in visited:visited.add(y);queue.append(y);tree.add((x,i))
    assert len(visited)==n
    weights=[[0]*d for _ in range(n)];index=0
    for x in range(n):
        for i in range(d):
            if (x,i) not in tree:
                weights[x][i]=((low>>index)&1)+2*((high>>index)&1);index+=1
    assert (low|high)>>index==0
    value=2*(weights[0][-1]+weights[w][-1])%4
    assert value==2
    groups={}
    for x in range(1,n):
        if good(x):continue
        c=[0];y=x
        while y:
            assert y not in c;c.append(y);y=product(y,x)
        assert len(c) in (2,4)
        groups[tuple(sorted(c))]=len(c)
    checks=0;fundamental=0
    for c,k in groups.items():
        rep=[-1]*n;orbit={}
        for x in range(n):
            if rep[x]>=0:continue
            members=[product(y,x) for y in c];assert len(set(members))==k
            orbit[x]=members
            for y in members:rep[y]=x
        potential={0:0};queue=deque([0])
        while queue:
            x=queue.popleft()
            for i,y in enumerate(adj[x]):
                z=rep[y];a=(potential[x]+(4//k)*sum(weights[t][i] for t in orbit[x]))%4
                if z not in potential:potential[z]=a;queue.append(z)
                else:
                    assert potential[z]==a,(c,x,i,z,potential[z],a)
                    fundamental+=1
                checks+=1
        assert len(potential)==len(orbit)
    print(f'PASS q={q} order={n} rank={index} bad_cyclic={len(groups)} quotient_edges={checks} fundamental_cycles={fundamental} target={value}')
    print('certificate_sha256='+hashlib.sha256(f'{low:x}:{high:x}'.encode()).hexdigest())
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--q',type=int,choices=(2,4),default=4);p.add_argument('log');a=p.parse_args()
    s=open(a.log).read();m=re.search(r'character_low=([0-9a-f]+) character_high=([0-9a-f]+)',s);assert m
    verify(a.q,int(m[1],16),int(m[2],16))
