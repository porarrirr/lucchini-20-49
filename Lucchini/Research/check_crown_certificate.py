"""Check an explicit Z/4 chain identity for the SL2(F4) crown.
Usage: python3 check_crown_certificate.py crown_certificate.txt
No linear algebra, external package, or random choices in the checker.
"""
from collections import deque
from itertools import product
from pathlib import Path
import sys

# 0, 1, a, 1+a with a*a=1+a.
MUL = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
I = (1,0,0,1)
H = [I] + [h for h in product(range(4), repeat=4)
           if h != I and MUL[h[0]][h[3]] ^ MUL[h[1]][h[2]] == 1]
assert len(H) == 60
index = {h:i for i,h in enumerate(H)}

def matmul(h,k):
    return tuple(MUL[h[2*i]][k[j]] ^ MUL[h[2*i+1]][k[2+j]]
                 for i in range(2) for j in range(2))

def action(h,w):
    out = 0
    for j in range(2):
        u,v = (w>>(4*j))&3, (w>>(4*j+2))&3
        out |= (MUL[h[0]][u]^MUL[h[1]][v])<<(4*j)
        out |= (MUL[h[2]][u]^MUL[h[3]][v])<<(4*j+2)
    return out

ht = [[index[matmul(h,k)] for k in H] for h in H]
at = [[action(h,w) for w in range(256)] for h in H]
N = 60*256

def mul(q,r):
    return 256*ht[q//256][r//256] + ((q%256)^at[q//256][r%256])

def forbidden(q):
    q2 = mul(q,q)
    if mul(q2,q2) != 0: return False
    if q//256: return True
    a,b,c,d = (q>>0)&3,(q>>2)&3,(q>>4)&3,(q>>6)&3
    return MUL[a][d]^MUL[b][c] == 0

G = (65,256*index[(0,1,1,1)],256*index[(0,1,1,2)])
assert not forbidden(G[0])
assert sum(forbidden(q) for q in range(N)) == 3916
T = [[mul(q,g) for g in G] for q in range(N)]
paths = {0:()}; todo = deque([0])
while todo:
    q = todo.popleft()
    for j,r in enumerate(T[q]):
        if r not in paths:
            paths[r] = paths[q]+(j,); todo.append(r)
assert len(paths) == N

# Retain ALL original directed edges (no tree reduction or cycle collapse).
chain = [[0,0,0] for _ in range(N)]
def walk(start, word, c):
    q = start
    for j in word:
        chain[q][j] += c
        q = T[q][j]
    return q

# Subtract x^4, then add every certificate term.
assert walk(0,(0,)*4,-1) == 0
terms = 0
for line in Path(sys.argv[1]).read_text().splitlines():
    c,q,a,j = map(int,line.split())
    assert c in (1,2,3) and 0 <= q < N and forbidden(q)
    if a == -1:
        assert j == -1 and walk(0,paths[q]*4,c) == 0
    else:
        assert 0 <= a < N and 0 <= j < 3
        b = T[a][j]; t=0
        for _ in range(4):
            v = walk(t,paths[a],c); assert v == mul(t,a)
            chain[v][j] += c
            v = T[v][j]
            assert walk(t,paths[b],-c) == v
            t = mul(t,q)
        assert t == 0
    terms += 1

# A 2-cell boundary has support on a y^3 or z^5 cycle, with
# constant coefficient around that cycle. The cycles are disjoint per label.
assert all(c[0]%4 == 0 for c in chain)
for j,n in ((1,3),(2,5)):
    for q in range(N):
        assert chain[q][j]%4 == chain[T[q][j]][j]%4
        r=q
        for _ in range(n):r=T[r][j]
        assert r==q
print(f'PASS: {terms} terms; all {3*N} directed edge coefficients verified modulo 4')
