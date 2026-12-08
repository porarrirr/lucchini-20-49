"""Independent finite checks for the #96/#93 marking and crown obstruction."""
from itertools import product
from collections import Counter

def fm(a,b):
    z=(a if b&1 else 0)^((a<<1) if b&2 else 0)
    return z^(7 if z&4 else 0)
def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return (fm(a,e)^fm(b,g),fm(a,f)^fm(b,h),fm(c,e)^fm(d,g),fm(c,f)^fm(d,h))
I=(1,0,0,1)
H=[I]+[x for x in product(range(4),repeat=4) if x!=I and fm(x[0],x[3])^fm(x[1],x[2])==1]
idx={x:i for i,x in enumerate(H)}
T=[[idx[mul(x,y)] for y in H] for x in H]
def order(i):
    v=i;k=1
    while v:v=T[v][i];k+=1
    return k
def gen(a,b):
    todo=[0];seen={0}
    for v in todo:
        for g in (a,b):
            x=T[v][g]
            if x not in seen:todo.append(x);seen.add(x)
    return len(todo)
mark=next((a,b) for a in range(1,60) if order(a)==3 for b in range(1,60) if order(b)==5 and gen(a,b)==60)
assert mark==(2,3)
assert H[2]==(0,1,1,1) and H[3]==(0,1,1,2)
print('PR96 matrix marking',mark,H[2],H[3])
print('PR93 marking',tuple(sum(v<<(2*i) for i,v in enumerate(x)) for x in (H[2],H[3],I)))
print('H order distribution',Counter(map(order,range(60))))
def act(g,v):
    a,b,c,d=g;x,y=v
    return (fm(a,x)^fm(b,y),fm(c,x)^fm(d,y))
def xor(u,v):return tuple(a^b for a,b in zip(u,v))
def D(g):
    a,b,c,d=g;return (fm(fm(a,b),fm(a,b)),fm(fm(c,d),fm(c,d)))
assert all(D(mul(g,h))==xor(D(g),act(g,D(h))) for g in H for h in H)
V=list(product(range(4),repeat=2))
assert all(any(D(g)!=xor(act(g,v),v) for g in H) for v in V)
assert len({act(g,(1,0)) for g in H})==15
fixed=[v for v in V if all(act(g,v)==v for g in H if act(g,(1,0))==(1,0))]
assert set(fixed)=={(x,0) for x in range(4)}
count=0
for a,b in product(range(60),repeat=2):
    if gen(a,b)!=60:continue
    count+=1
    g,h=H[a],H[b];pairs=set()
    for v in V:
        x=xor(act(g,v),v);y=xor(act(h,v),v)
        for c in range(4):
            pairs.add(tuple(a^fm(c,b) for a,b in zip(x+y,D(g)+D(h))))
    assert len(pairs)==64
assert count==2280
print('3600 cocycle equations; non-inner; fixed line; generating pair evaluation rank 3 verified for',count,'pairs')
