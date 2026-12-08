"""Independent finite checks of the crown facts used with a selective lift."""
from crown_word_lift import Crown, decode, det, gf4


def main():
    g=Crown()
    mat=[decode(n) for n in range(256) if det(n)==1]
    ident=g.e>>8
    def act(h,v):
        a,b,c,d=mat[h]
        x,y=v&3,v>>2
        return (gf4(a,x)^gf4(b,y)) | ((gf4(c,x)^gf4(d,y))<<2)
    def cmul(h,k):
        return g.hm[h][k]
    def field_mul(lam,v):
        return gf4(lam,v&3)|(gf4(lam,v>>2)<<2)
    def generated(h,k):
        seen={ident}
        queue=[ident]
        for v in queue:
            for a in (h,k):
                w=cmul(v,a)
                if w not in seen:
                    queue.append(w)
                    seen.add(w)
        return len(seen)
    def order(h):
        a=h
        n=1
        while a!=ident:
            a=cmul(a,h)
            n+=1
        return n
    def cocycle(h):
        a,b,c,d=mat[h]
        u,v=gf4(a,b),gf4(c,d)
        return gf4(u,u)|(gf4(v,v)<<2)
    assert all(cocycle(cmul(h,k))==cocycle(h)^act(h,cocycle(k))
               for h in range(60) for k in range(60))
    assert all(any(cocycle(h)!=v^act(h,v) for h in range(60))
               for v in range(16))
    orders=[order(h) for h in range(60)]
    assert set(orders)=={1,2,3,5}
    cnt=0
    for h in range(60):
        for k in range(60):
            if orders[h]==3 and orders[k]==5:
                assert generated(h,k)==60
            if generated(h,k)==60:
                # A 3-dimensional F4 evaluation subspace inside V^2.
                evaluations={
                    (v ^ act(h,v) ^ field_mul(lam,cocycle(h)),
                     v ^ act(k,v) ^ field_mul(lam,cocycle(k)))
                    for v in range(16) for lam in range(4)}
                assert len(evaluations)==64
                cnt+=1
    def span(vectors):
        basis={}
        for w in vectors:
            while w:
                p=w.bit_length()-1
                if p not in basis:
                    basis[p]=w
                    break
                w^=basis[p]
        return len(basis)
    good=[w for w in range(256) if det(w)]
    assert len(good)==180
    for w in good:
        assert span(act(h,w&15)|(act(h,w>>4)<<4) for h in range(60))==8
    print(f"PASS crown: 3600 cocycle identities, {cnt} generating H pairs,"
          " 480 pairs of orders 3 and 5, 180 full-rank translation spans")


if __name__=="__main__":
    main()
