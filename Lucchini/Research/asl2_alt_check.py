"""Exact GF(2) rank check for Hom_SL2(4)(exterior^2 V,V)."""
from itertools import combinations, product
import sys


def mul(a,b):
    c=0
    while b:
        if b&1:
            c ^= a
        b >>= 1
        a <<= 1
        if a&4:
            a ^= 7
    return c


def action(h,v):
    a,b,c,d=h
    x,y=v&3,v>>2
    return (mul(a,x)^mul(b,y)) | ((mul(c,x)^mul(d,y))<<2)


def gf2_rank(rows):
    pivots={}
    for row in rows:
        while row:
            i=row.bit_length()-1
            if i in pivots:
                row ^= pivots[i]
            else:
                pivots[i]=row
                break
    return len(pivots)


if __name__=='__main__':
    H=[h for h in product(range(4),repeat=4)
       if mul(h[0],h[3])^mul(h[1],h[2]) == 1]
    pairs=list(combinations(range(4),2))
    rows=[]
    for h in H:
        images=[action(h,1<<i) for i in range(4)]
        for k,(i,j) in enumerate(pairs):
            a,b=images[i],images[j]
            exterior=[((a>>u&1)*(b>>v&1))^((a>>v&1)*(b>>u&1))
                      for u,v in pairs]
            for out in range(4):
                # B(h e_i, h e_j) - h B(e_i,e_j) = 0.
                row=0
                for l,t in enumerate(exterior):
                    if t:
                        row ^= 1<<(4*l+out)
                for l,img in enumerate(images):
                    if img>>out&1:
                        row ^= 1<<(4*k+l)
                rows.append(row)
    rank=gf2_rank(rows)
    assert len(H)==60 and rank==24
    print(f'Python {sys.version.split()[0]}; |SL2(4)|={len(H)}; equations={len(rows)}; rank={rank}; nullity={24-rank}')
