#!/usr/bin/env python3
"""Independent finite certificate checker (Python 3.13, standard library).

Global: 3049 transferred fundamental-cycle equations XOR to 0=1.
Local: explicit Z/4 characters satisfy every BAD fourth-power relation.
No Gaussian elimination, external group library, floating point, or Lean.
"""
from itertools import product
from collections import deque
import argparse
import base64
import hashlib
import zlib

SELECTED = [1296,3395,3373,1341,1370,3385,3357,3473,1465,439,
            441,3446,3427,3459,3344,360,292,3367,375,3479]
GLOBAL_CERT = (
"eNrt23tQVFUcB/C7uxfYpY2WQEAQ57IPWGBzYBdIlsJd2aBoZ4WEwAcDBcIygLLEpm1gCy47vJaHGC/lJSCS8oZE0URaFjKYwUESw5QCwQpDjBU2MoL/aspyptFk5veZe/6453fmnHu+f9w5/xyfxNmx0wSLSuVDTYFaesNMeFw6mZfgshCs6rLXKRqyxQ6Fzi3nwrxKQwpNaqUTofeKsyeq6WOhgrPhk/ElQTLB6HffoC97lshDbH5QHVxATU7tPT/vGZ+p386xnzL6PvPTUV1qjrXI7LCP3TEHIY7Q87BqwlgYNxdetlmVHkl1XRqwliZvi40wSN5VwmzUu8+uIoi49VSb6sWUA3Ub9JdkvPm7Fz10LcyprYNOxg9uIsuZ6lx8Lc5N8uuF/HiuZXFAky1P0vtVofZt+rRtbcVQqNZRrm71j+e86Wy+rPW9zHWI3CReDt/VNdzd/9uhFlVU8VSXISs9+peMpIG24qFQM2Ple9rWnTsWNiFeYjcpzV0e4p3oMVvH2PtjQK/Q5fUPSl8UZzCRT5hIUTeKVbp40tpdXlHjyCQBj+hWH8jYx2+THW2sqXpJIy1BMZn7fo3+886sfoT4rrNVh4lBcf7BufU+WGAngXlJXZ995qRBerSk0IFuTEcszjeuK0jOEGk+p+fkcrtC69oMq3eX3c7JMXpwO/FD2bbO8Y3lAsmWxWitX5Io60yha1RgeYH/WB+DU90enOPpnXBkH/nEdGdnUXBvmXfIXNXIZN1HZc3XLCRKZdDELUeHzZUuO5pe7dD42kWdvb5/MOuKe16M6P6NK2366RgShq3PRFb5maIJw6dbpr9WWSnja1Jlrs0DcjrFms8n+eJ44+8E8sZrUQEiR+ToYf5nJ/NIPzGYeAWCY+JjLEvjLDkHGJb9dpI42thFkh8mlKcjxAh+t+kRYgZ/I3JusXxPkN3MdmqENSn6W3Y79jGfod6aYooScasrK2fkPPTaqJkTAXkUbKUpEN4fenB/quMxlKVY+bjVh7Ly+pcBjwFDsJR/G4MiT9bK/N2Prv7Tlihqq940pyC8tqnz1kg+6xSNOztfH+DnfeGqlrvIjmWnxe5hudGuS3y2PCcm6YrQIWZfQ41e9c1IQ3YcmXLIVs/+aDNxVjf8/rHBO06qZI/XKpI49JlxRqp4ew/VNJuV+4aNfyXG9qKau/MaGChv5jjVSDMXjZF3fkFh7yZTkB5BH1lobkSI+PIyzzDLwDE15oRCHcFVGKbktdrfqViqeQv7ecTmEjWQNHf1rk7/SScJwFoysK7RfkMaDbtnZSlA8RQa7m/+RXiICYBnUyJHlN+PCLCnf2gAAPxHYR1eDBwFcgBgLarEwfEYAAAAeOpe4MkhBAAAAAAAAAAAAADw7CJCBACsVTyIAAAAAPgf4CACAAAAAAAAHhdcEwRgDcP/Dod3eSw="
)
LOCAL_CERT = {
"one":"eNoBAQH+/rePqMaXO756LbXU/8Lv87xVzhdoItIHPpp2XkNwyIhCsqQcaucwe/wIs2Woc6j99g4wyQQgzBmkZJxIgF6tMwD9HkwSrQAsnboyKF6YVIpSA5atzajEnIFEXw4AMg2YcIYA9SLYjwUBhAilP/cElaQyDgUx7FU+hDQhBNDE4HwaAp0AAwBxAFWSghYBABjVBAIYAACAAgBCqISADRkgXrEBAABHmSXkf6B3kD2MQA2qBugEykLMZERmZ1KAP9QNyga5d3t5CEinCQXkDBDGSskMEt5JEyREYSF6bA3kUnuD0hXuRuBPXaeRbpMs1U6xahMGMzJTqhXp1WjHGYb1tqYBR8po+g==",
"full":"eNoBgQJ+/VHzMo0fc4j4/AzeBrxSxYqfYmsmZPYLDf7sYDc7fXJOQ+NCIxulwJho7z+oWiBFKaYetnZjJ73q/8itZExK7uOSupM/Tf7QvRDYGnxZHBkNDn4zGdpeEaILpQcgsbletKs1pxH2zeuL91Ewh0pPp8oXMRPF45C+3+SAb4944i08CAwSPhF7ULsEnVi8XHHO8fc7p+tOVbYy0O9QJ4YO4GFR0VgflGcSMmcNlK4YMOYJrrMuVi3P6uRM7CXgC/SIuVv92/Zblp2FFsKAPWrEO78k1NT3MB1iorVoEPjghyZFD8YX7eNsQZkoFr8Q9ybKQpOs/MuAL9M2YvMaoNxZ9Is5HB49hNhZH01FHUSQmmY6vd3b7uEAGyT6g3iqNZhthijHyuh5pL0c3oqLI99Uy2keRMs5jQAKkgQCEItswAIXsMAGFpmgBEnmYL9g0oKYNmKjaEgAQEBGYHyBESiFUBiBEQAEAAQAgEgIAQEAAAAAEIAQCEMgRMBDC0CDFDxY1q5NW5q0ABgNYbblDMYBVPCuCCKJQh1wVIsec+KLG6W45FU51FaGORR4VJAslkw0W620mXpzP0bJ4P3FGrktr/EhtVbM6DOfZnk8WuJJAY97VORFXkdtFNUJDlKgu9mxwLFxZl2je3eXLY9TCo1Byt/j/JZv3OgXwAs2iPxJtO83vd3vETdlgDRf8SkCw2wh9YXsEzXUt+TNAS8h5H9DIR0IlkxCSx6mhgLS03eZYN9f74bHNPw14NyoZYLq182febhWT7zX+dh3XXtjSbVodFdWBjgyCdxTARRugOAdSv+yT4fjRchDmQY7gb5IeS/v85h21Y0Tlhhnwe1YyGW2O/kBGRooZw==",
"s3full":"eNoBgAR/+0REcnSfzGWlfu2dflOLEwUra1jGxZYK2bSWCKJgdTA1g0jHkC5BQZKZVSzNw1TU4vrgp+hefiNlL/ByaxiO8+AknF4O6xE0DR4mRqPUIAzl+exuId7Bo/nVXcaenH3BbmECFJa0so1V1Whu7ygnZhU4Lmp2PpKoUXJp5AN/OviIdOSeA4r+98085rlKKK6P/eTXFydCUTpl1JKXhJxwD4HKWY7rPFI0D1SCq21rvwhcXfFNNKgd+Cb3Vh9SUT49mC7L9ZTGULaqkEjH+xpB61wViXqN0/2vuCwTc7MBgBpdLfCdck0zuwn9JiqZoFJKQ2KNQXTSua+R0j9/LsEmCrCT7KZOKIokb4U0smxAuq10rBz+MHkVpkiUEhR4BqmyGqRMnMNLE1IRHm+yC/Bs2uCxFackewVOXTnbZZLydLerodQdBPOtmhTl6k0xNAhB4kEci8RiUn0+J4dIUxBxn82Dc/B0QUBPfoRV2QU6yLlIcNNjehgzsIJKxsYxu3qYaJsZZJSbwiT7IMVP45m8Hr8oC8kcbUy3Qmrj6zqDNbOz6P0aiSIey8ZOKOfGCNDcAExZertkXAtPlg9Ifs0K38AfZGTTnTh0vzEpW5tiP8Ho93QIfovRyZcbHHiIk0JnGYE2mwYBxclNDK3fTwKS85850QS3jc9Sck5Nj6wLo+3p1zAKyGaQBAamQgAAAAAAhAAAUAAFQAEAIBBKBJF8bLyLh8d6hFIGY52Wy9ms2zwqaGZ0+GvFOmu1/UTlj6R+A9wFKQwCIhHQ5FhrLon+yO0iicIGwWhgoTbZofRzrg2BakD+dyTVKkD2C39PBzWzseoH7yCj8tOIKw3nyYGrljhA7XBJDD1DwpfSKY00krfkjcJgdLuD48NruTAex6DRUPbTcNObAbgnNjQOguBsFIum89dhbNpqLR/3Wvw9zp9i6Xm2Emw0ntXICNUs0r183nKEYx1bW+l9KKbc0kJbDaCo1YTAv1V/nf6v24dhcRCtRC/3cSmWyiW34dConPn+eylr03I0GDF+JOdfik3kDlY5J3k1bhSUYHGoVHQ6UQpzcyUqscWpwMD1DoFOxAMRwrmhpn3bmvPAjM2IBovwKjHJzTMbvV4qj+aSuX0mMliFF3GNDoaRKGVyhvqUBSjwwibxak8Vm45/duWEhLaMTdCOykfd07CXnDSMA/y5sx5Q5YXas3/acI5MSBfwG0X/9vYHjZHEBRfGa2N9GThgf0ykBunjPEvp7iNP/r2MUS1ipC4m2OEzlaXFsNFEoV/S/BKJ4H0bjIP0BZ3k7YzYS3IVvAyEEc2dn8k0GbDDmABXRCDWWv1ux/8pGeSKEZ71ecLo8fuwez8QGeEgRMPOkTg0lBRtkajhL5gZvmkUwPMhEEhV8Ezvv9J5IgGYAQ3YUDOsyLka0B0Z7NOi38DMWz4WTqxfp/O9sA69+6lW/3eNtVuxem4YGAarg8Gi+MKQ1w2sAUzTNJpMTvqTaDHr356RDTyXWHtxrcW/mdeokBnVptdX+jDulYu/yrsWH5Trr3JZMOs="
}

def decode(s):
    return zlib.decompress(base64.b64decode(s))

def fm(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return r

def dot(a,b,c,d):
    return fm(a,b)^fm(c,d)

def setup(mode):
    I=(1,0,0,1)
    if mode in ('global','s3full'):
        field=range(4 if mode=='global' else 2)
        hs=[I]+[h for h in product(field,repeat=4)
                if h!=I and dot(h[0],h[3],h[1],h[2])==1]
    else:
        hs=[(1,i,0,1) for i in range(4 if mode=='full' else 2)]
    hi={h:i for i,h in enumerate(hs)}
    hm=[[hi[(dot(a,e,b,g),dot(a,f,b,h),dot(c,e,d,g),dot(c,f,d,h))]
         for e,f,g,h in hs] for a,b,c,d in hs]
    act=[[dot(a,v&3,b,(v>>2)&3)|(dot(c,v&3,d,(v>>2)&3)<<2)|
          (dot(a,(v>>4)&3,b,(v>>6)&3)<<4)|(dot(c,(v>>4)&3,d,(v>>6)&3)<<6)
          for v in range(256)] for a,b,c,d in hs]
    def mul(x,y):
        return (hm[x>>8][y>>8]<<8)|((x&255)^act[x>>8][y&255])
    def power(x,k):
        y=0
        for _ in range(k):y=mul(y,x)
        return y
    w=65
    if mode=='global':
        h3=hi[(0,1,1,1)]
        h5=next(j for j in range(1,60) if hm[j][j]!=0 and hm[hm[j][j]][j]!=0)
        gens=[h3<<8,h5<<8,w]
        assert power(gens[1],5)==0
    elif mode=='s3full':
        gens=[hi[(1,1,0,1)]<<8,hi[(0,1,1,0)]<<8,w,2,8,32,128]
    else:
        gens=[4,8,128,256]+([512] if mode=='full' else [])+[w]
    n=len(hs)*256;d=len(gens)
    rg=[[mul(x,g) for g in gens] for x in range(n)]
    # Left coset quotient by the order-five subgroup, or trivial local quotient.
    h=gens[1] if mode=='global' else 0
    l=5 if mode=='global' else 1
    oid=[-1]*n;reps=[]
    for x in range(n):
        if oid[x]>=0:continue
        j=len(reps);reps.append(x);y=x
        for _ in range(l):
            assert oid[y]<0;oid[y]=j;y=mul(h,y)
        assert y==x
    nn=len(reps);assert nn*l==n
    qrg=[[oid[y] for y in rg[x]] for x in reps]
    def cocycle(x,y):
        u=x&255;v=(mul(x,y)&255)^u
        return dot(u&3,(v>>6)&3,(u>>2)&3,(v>>4)&3)&1
    paths=[-1]*nn;paths[0]=0;central=[0]*nn;queue=[0];tree=set()
    for x in queue:
        for i,y in enumerate(qrg[x]):
            if paths[y]<0:
                paths[y]=mul(paths[x],gens[i])
                central[y]=central[x]^cocycle(paths[x],gens[i])
                queue.append(y);tree.add(x*d+i)
    assert len(queue)==nn
    jmap=[-1]*(nn*d);f0=[]
    for x in range(nn):
        for i,y in enumerate(qrg[x]):
            e=x*d+i
            if e not in tree:
                jmap[e]=len(f0)
                f0.append(central[x]^cocycle(paths[x],gens[i])^central[y])
    m=len(f0);assert m==1+(d-1)*nn
    inds=[jmap[oid[x]*d+i] for x in range(n) for i in range(d)]
    target=0
    wi=gens.index(w)
    for x in (0,w):
        j=inds[x*d+wi]
        if j>=0:target^=1<<j
    assert target and sum(f0[j] for j in range(m) if target>>j&1)%2==1
    def good(x):
        return x<256 and dot(x&3,(x>>6)&3,(x>>2)&3,(x>>4)&3)!=0
    bad4=[];bad2=[]
    for q in range(1,n):
        q2=mul(q,q)
        if q2==0 and not good(q):bad2.append(q)
        elif q2 and mul(q2,q2)==0 and q<mul(q2,q):bad4.append(q)
    return n,d,m,rg,inds,mul,f0,bad4,bad2

def rows(q,o,n,d,rg,inds,mul,f0):
    """Return (odd coefficient bitset, signed low-digit sum mod 4).
    Each row is the transfer of one fundamental cycle, projected to the
    quotient by the order-five subgroup in global mode.
    """
    orb=[-1]*n;rep=[];members=[]
    for x in range(n):
        if orb[x]!=-1:continue
        rr=len(rep);rep.append(x);a=x;C=[]
        for _ in range(o):
            assert orb[a]==-1;orb[a]=rr;C.append(a);a=mul(q,a)
        assert a==x;members.append(C)
    edges=[]
    for C in members:
        rr=[]
        for i in range(d):
            counts={}
            for x in C:
                j=inds[x*d+i]
                if j>=0:counts[j]=counts.get(j,0)+1
            bits=sum(1<<j for j,c in counts.items() if c%2)
            val=sum(c*f0[j] for j,c in counts.items())%4
            rr.append((bits,val))
        edges.append(rr)
    tree=set();path={0:(0,0)};todo=deque([0])
    while todo:
        a=todo.popleft()
        for i,y in enumerate(rg[rep[a]]):
            b=orb[y]
            if b not in path:
                u,v=path[a];x,s=edges[a][i]
                path[b]=(u^x,(v+s)%4);tree.add((a,i));todo.append(b)
    assert len(path)==len(rep)
    for a,x in enumerate(rep):
        for i,y in enumerate(rg[x]):
            if (a,i) in tree:continue
            b=orb[y];u,v=path[a];s,t=edges[a][i];e,f=path[b]
            yield u^s^e,(v+t-f)%4

def run(mode):
    n,d,m,rg,inds,mul,f0,bad4,bad2=setup(mode)
    print(mode,'group order',n,'rank',m,'BAD cyclic subgroups',len(bad4),len(bad2))
    def rr(q,o):
        return rows(q,o,n,d,rg,inds,mul,f0)
    if mode=='global':
        assert (n,d,m,len(bad4),len(bad2))==(15360,3,6145,1800,315)
        assert set(SELECTED)<=set(bad4)
        raw=decode(GLOBAL_CERT)
        assert hashlib.sha256(raw).hexdigest()=='82bc419940f79881ff3e48d81451f3b7d639edf2def39d3ad89cc4b4eb427aa4'
        bits=int.from_bytes(raw,'little')
        assert bits.bit_count()==3049
        k=0;v=0
        for q in SELECTED:
            count=0
            for a,b in rr(q,4):
                assert b%2==0
                if bits>>k&1:v^=(a<<1)|(b//2)
                k+=1;count+=1
            assert count==7681
        assert bits>>k==0 and v==1
        print('PASS: 3049 regenerated equations XOR to 0=1; rank 6145, 20 cyclic subgroups')
    else:
        f1=int.from_bytes(decode(LOCAL_CERT[mode]),'little')
        assert f1>>m==0
        for q in bad4:
            for a,b in rr(q,4):
                assert (b+2*((a&f1).bit_count()%2))%4==0
        for q in bad2:
            for a,b in rr(q,2):
                assert b%2==0
        print('PASS: explicit local character satisfies all BAD constraints and detects z^4')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--mode',choices=['global','one','full','s3full'],default='global')
    run(p.parse_args().mode)
