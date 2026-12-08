"""Direct exponent-240 lift of a class-two binary separator.

Usage: python3 agent05_exp240_lift.py --self-test
       python3 agent05_exp240_lift.py sample.dual.gz frame.jsonl.gz
The second mode independently replays root constants and the root frame only;
full orbit coverage must separately be verified from PR #93.
"""
import gzip
import json
import random
import sys


def gf(a, b):
    z = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return z ^ (7 if z & 4 else 0)


def decode(n):
    return tuple((n >> (2*i)) & 3 for i in range(4))


def encode(v):
    return sum(a << (2*i) for i, a in enumerate(v))


def det(n):
    a,b,c,d = decode(n)
    return gf(a,d) ^ gf(b,c)


def crown():
    h = [decode(i) for i in range(256) if det(i) == 1]
    ids = {a:i for i,a in enumerate(h)}
    hm = [[ids[tuple(gf(a[i], b[j]) ^ gf(a[i+1], b[j+2])
                     for i in (0,2) for j in (0,1))] for b in h] for a in h]
    act = [[encode(tuple(gf(a[i],b[j]) ^ gf(a[i+1],b[j+1])
                         for j in (0,2) for i in (0,2)))
            for b in map(decode,range(256))] for a in h]
    e = ids[decode(65)] << 8
    def mul(x,y):
        return (hm[x>>8][y>>8] << 8) | ((x&255) ^ act[x>>8][y&255])
    def bad(x):
        if x>>8 == e>>8 and det(x&255):
            return False
        t = mul(x,x)
        return mul(t,t) == e
    gens = [e|65, ids[decode(84)]<<8, ids[decode(148)]<<8]
    q, index, paths, right, tree = [e], {e:0}, [()], [], set()
    for i,x in enumerate(q):
        row=[]
        for j,g in enumerate(gens):
            y=mul(x,g)
            if y not in index:
                index[y]=len(q); q.append(y); paths.append(paths[i]+(j+1,)); tree.add(3*i+j)
            row.append(index[y])
        right.append(row)
    assert len(q)==15360
    left=[[0]*3 for _ in q]
    for i,row in enumerate(right):
        for j,v in enumerate(row): left[v][j]=i
    chord={e:i for i,e in enumerate(e for e in range(3*len(q)) if e not in tree)}
    assert len(chord)==30721
    def walk(w):
        at=0; letters=[]
        for a in w:
            assert a in (-3,-2,-1,1,2,3)
            j=abs(a)-1
            if a<0: at=left[at][j]
            i=chord.get(3*at+j)
            if i is not None: letters.append((i+1) if a>0 else -(i+1))
            if a>0: at=right[at][j]
        return at,letters
    return q,paths,bad,walk


def vec(line):
    return sum(int(x,16) << (64*i) for i,x in enumerate(line.split()))


def omega(a,b,rows):
    return sum(ai*sum(bj for j,bj in enumerate(b) if r>>j&1)
               for ai,r in zip(a,rows)) % 4


def mul4(x,y,rows):
    a,s=x; b,t=y
    return tuple((i+j)%4 for i,j in zip(a,b)), (s+t+omega(a,b,rows))%4


def inv4(x,rows):
    a,s=x
    return tuple(-i%4 for i in a), (-s+omega(a,a,rows))%4


def lift(v,z,d):
    return tuple(v>>i&1 for i in range(d)),z


def self_test():
    rng=random.Random(2049); checks=0
    for d in range(1,5):
        for _ in range(50):
            rows=[rng.randrange(1<<d) for _ in range(d)]
            for _ in range(100):
                a,b,c=[(tuple(rng.randrange(4) for _ in range(d)),rng.randrange(4)) for _ in range(3)]
                e=((0,)*d,0)
                assert mul4(mul4(a,b,rows),c,rows)==mul4(a,mul4(b,c,rows),rows)
                assert mul4(a,inv4(a,rows),rows)==e
                sq=mul4(a,a,rows); fourth=mul4(sq,sq,rows)
                assert mul4(fourth,fourth,rows)==e
                for z in (0,1):
                    w=(tuple(2*rng.randrange(2) for _ in range(d)),z+2*rng.randrange(2))
                    assert mul4(w,w,rows)==((0,)*d,2*z)
                checks+=1
    print('PASS:',checks,'exact mod-4 associativity/inverse/exponent/lift controls')


def replay(dual_path,frame_path):
    q,paths,bad,walk=crown()
    with gzip.open(dual_path,'rt') as f:
        tag,d,n=f.readline().split(); d,n=int(d),int(n)
        assert (tag,d,n)==('crown-central-dual-v1',173,30721)
        square=vec(f.readline()); cross=[vec(f.readline()) for _ in range(d)]
        rows=[r | (((square>>i)&1)<<i) for i,r in enumerate(cross)]
        assert square.bit_length()<=d and all(r.bit_length()<=i for i,r in enumerate(cross))
        imgs=[]
        for _ in range(n):
            z,*v=f.readline().split(); z=int(z); v=vec(' '.join(v))
            assert z in (0,1) and v.bit_length()<=d
            m=sum(((r&v).bit_count()%2)<<i for i,r in enumerate(rows))
            imgs.append((v,z,m,(m&v).bit_count()%2))
        assert not f.read().strip()
    def binary(w):
        at,letters=walk(w); assert at==0
        v=z=0
        for a in letters:
            u,t,m,s=imgs[abs(a)-1]
            z^=t^((v&m).bit_count()%2)^(s if a<0 else 0); v^=u
        return v,z
    count=0
    for x,w in zip(q,paths):
        if bad(x): assert binary(w*4)==(0,0); count+=1
    assert count==3916
    count2=0
    with gzip.open(frame_path,'rt') as f:
        for line in f:
            w=tuple(json.loads(line)); at,_=walk(w)
            assert bad(q[at]) and binary(w*4)==(0,0); count2+=1
    assert count2==30548 and binary((1,)*4)==(0,1)
    at,letters=walk((1,1)); assert at==0 and len(letters)==1 and letters[0]>0
    v,z,*_=imgs[letters[0]-1]; u=lift(v,z,d)
    t=mul4(u,u,rows); eighth=mul4(t,t,rows)
    assert eighth==((0,)*d,2)
    print('ROOT REPLAY PASS:',len(q),n,d,count,count2,'x^2 chord',letters[0], 'x^8 central',eighth[1])
    print('NOT a full orbit replay: verify #93 normal-core coverage separately.')


if __name__=='__main__':
    if sys.argv[1:]==['--self-test']: self_test()
    elif len(sys.argv)==3: replay(*sys.argv[1:])
    else: raise SystemExit(__doc__)
