"""Test ordinary induced extension followed by killing bad fourth powers.

The chosen local voltage certificate DOES NOT survive this repair.
Only a prefix of bad-power relations is needed. All arithmetic is exact.
Python 3.13.5, NumPy 2.3.5.
"""
import numpy as np
from collections import Counter
from sylow_voltage_certificate import verify, GENS, mat, det, prod, I, U, IDENTITY, forbidden

def main():
    G,ix,parent,nxt,chi=verify(); N=len(G)
    H=sorted(h for h in range(256) if det(h)==1)
    hi={h:i for i,h in enumerate(H)}
    T=[I,U,73,77]
    assert len(H)==60
    act=np.array([[mat(h,w) for w in range(256)] for h in H],dtype=np.int32)
    hm=np.array([[hi[mat(h,j)] for j in H] for h in H],dtype=np.int32)
    gw=np.array([w for w,h in G],dtype=np.int32)
    gh=np.array([hi[h] for w,h in G],dtype=np.int32)
    # Coordinates are left cosets P t_i, each in the local BFS order.
    reps=[I]; seen=set(T)
    for h in H:
        if h not in seen:
            reps.append(h)
            seen.update(mat(t,h) for t in T)
    assert len(reps)==15
    wh=np.concatenate([gw+256*hm[gh,hi[h]] for h in reps])
    M=len(wh)
    assert len(set(wh))==M==15360
    enc=np.empty(M,dtype=np.int32); enc[wh]=np.arange(M)
    ww=wh%256; hh=wh//256
    def rt(q):
        w,h=q
        return enc[(ww^act[hh,w])+256*hm[hh,hi[h]]]
    locenc=np.full(60*256,-1,dtype=np.int32)
    locenc[gw+256*gh]=np.arange(N)
    def lrt(q):
        w,h=q
        return locenc[(gw^act[gh,w])+256*hm[gh,hi[h]]]
    # Canonical local lifts t_p via BFS.
    vol=np.zeros((N,N),dtype=np.uint8)
    for u,(v,k) in enumerate(parent[1:],1):
        vol[u]=(vol[v]+chi[lrt(G[v]),k])%4

    # Any relation word gives a kernel element. Use 55 convenient relations
    # (a full presentation is not needed for the negative induction test).
    def inv(w): return [-x for x in w[::-1]]
    def comm(a,b): return a+b+inv(a)+inv(b)
    def wordval(w):
        g=IDENTITY
        for a in w: g=prod(g,GENS[abs(a)-1])
        return g
    W=[[i] for i in range(1,5)]+[comm([5],[i]) for i in range(1,5)]
    basewords={0:[]}
    for w in W:
        b,h=wordval(w); assert h==I
        for a,v in list(basewords.items()): basewords[a^b]=v+w
    assert len(basewords)==256
    rels=[w+w for w in W]+[comm(w,z) for i,w in enumerate(W) for z in W[:i]]
    rels += [[5,5],[6,6],comm([5],[6])]
    for h in [[5],[6]]:
        for w in W:
            v=wordval(h+w+inv(h))
            rels.append(h+w+inv(h)+inv(basewords[v[0]]))
    assert len(rels)==55
    R=[]
    for r in rels:
        assert wordval(r)==IDENTITY
        at=np.arange(N); v=np.zeros(N,dtype=np.int32)
        for a in r:
            k=abs(a)-1
            if a>0:
                v+=chi[at,k]; at=nxt[at,k]
            else:
                at=nxt[at,k]; v-=chi[at,k]
        assert np.all(at==np.arange(N))
        R.append(v%4)
    R=np.array(R,dtype=np.uint8)

    # Binary row space inside even voltages; each row is a bad power or
    # the difference of two bad powers. No assumption about full rank.
    def toint(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    basis={}
    def insert(a):
        while a:
            j=a.bit_length()-1
            if j not in basis:
                basis[j]=a; return
            a^=basis[j]
    def contains(a):
        while a:
            j=a.bit_length()-1
            if j not in basis: return False
            a^=basis[j]
        return True
    def power(q,perm):
        label=perm[np.arange(15)*N]%N
        v=vol[label].reshape(M)
        p2=perm[perm]; p3=perm[p2]
        a=(v+v[perm]+v[p2]+v[p3])%4
        assert np.all(a%2==0),q
        return toint(a//2)
    x=(I,I)
    target=power(x,rt(x))
    assert target.bit_count()==15360
    count=0
    for h in H:
        if mat(h,h)!=I: continue
        for w in range(256):
            q=(w,h)
            if not forbidden(q): continue
            p=rt(q)
            insert(power(q,p))
            # Norm of a kernel word supported on the identity coset.
            # For a fixed coset it is zero by local verification; otherwise
            # there are exactly two blocks in the orbit.
            j=int(p[0]//N)
            if j:
                a=p[:N]%N; b=p[j*N:(j+1)*N]%N
                assert p[j*N]//N==0
                s=(R+R[:,b[a]])%4
                assert np.all(s%2==0),q
                vals=np.packbits(s//2,axis=1,bitorder="little")
                valsj=np.packbits(s[:,b]//2,axis=1,bitorder="little")
                for u,v in zip(vals,valsj):
                    insert(int.from_bytes(u.tobytes(),"little") |
                           (int.from_bytes(v.tobytes(),"little")<<(j*N)))
            count+=1
        if contains(target): break
    assert (count,len(basis),contains(target))==(512,525,True)
    print("Induced repair: bad elements processed",count,"span rank",len(basis),
          "target killed",contains(target))
    weights=Counter()
    for w in range(256):
        if not det(w): continue
        a=power((w,I),rt((w,I)))
        weights[a.bit_count()]+=1
        assert contains(a),w
    assert weights=={15360:120,0:60}
    assert np.all((R%2)==(R[:,:1]%2))
    print("All 180 good canonical fourth powers killed",dict(weights))

if __name__=="__main__":
    main()
