"""Test descent and the forbidden-lift condition for a central separator."""
import argparse
from dataclasses import dataclass

from crown_word_lift import Crown
from check_crown_central_dual import Dual


def bits(x):
    while x:
        t = x & -x
        yield t.bit_length()-1
        x ^= t


class Algebra:
    def __init__(self, dual):
        self.dual = dual
        self.d = dual.d
        self.polar = dual.cross.copy()
        for i, row in enumerate(dual.cross):
            for j in bits(row):
                self.polar[j] ^= 1 << i

    def polar_mask(self, v):
        return sum(((row & v).bit_count() % 2) << i
                   for i, row in enumerate(self.polar))

    def mask(self, v):
        return (self.dual.square & v) ^ sum(
            ((row & v).bit_count() % 2) << i
            for i, row in enumerate(self.dual.cross))

    def mul(self, a, b):
        v, s = a
        w, t = b
        return v ^ w, s ^ t ^ ((v & self.mask(w)).bit_count() % 2)

    def comm(self, v, w):
        return (v & self.polar_mask(w)).bit_count() % 2


@dataclass
class Action:
    algebra: Algebra
    basis: list

    def __post_init__(self):
        self.masks = [self.algebra.mask(v) for v, _ in self.basis]
        self.polar_masks = [self.algebra.polar_mask(v) for v, _ in self.basis]

    def apply(self, vz):
        v, z = vz
        w = 0
        for i in bits(v):
            u, t = self.basis[i]
            z ^= t ^ ((w & self.masks[i]).bit_count() % 2)
            w ^= u
        return w, z

    def check(self):
        pivots = {}
        for i, (v, _) in enumerate(self.basis):
            if (v & self.masks[i]).bit_count() % 2 != (self.algebra.dual.square >> i) & 1:
                return f"square relation {i}"
            for j, (w, _) in enumerate(self.basis[:i]):
                actual = (v & self.polar_masks[j]).bit_count() % 2
                expected = (self.algebra.dual.cross[i] >> j) & 1
                if actual != expected:
                    return f"commutator relation {i},{j} ({expected} -> {actual})"
            r = v
            while r:
                j = r.bit_length()-1
                if j not in pivots:
                    pivots[j] = r
                    break
                r ^= pivots[j]
        return None if len(pivots)==len(self.basis) else "singular parity matrix"


def signed_chords(g, chord, start, w):
    return (sign*chord[e] for e,sign in g.word_from_edges(start,w) if e in chord)


def inv(w):
    return tuple(-a for a in reversed(w))


def g_inv(g,q):
    # Q is tiny; use tree word to compute its inverse exactly.
    return g.q[g.endpoint(0,inv(g.word[g.idx[q]]))]


def verify_forbidden_parity(g, f, chord, generators, chosen):
    # All forbidden fourth powers have the same zero projected parity,
    # not just sampled rows: constants plus the norm of each basis vector.
    inverses={q:g_inv(g,q) for q in g.q}
    seen=set()
    constants=reps=norms=0
    for q in g.q:
        try:
            g.forbidden_order(q)
        except ValueError:
            continue
        w=g.word[g.idx[q]]
        assert f.evaluate(signed_chords(g,chord,0,w*4))[0]==0
        constants+=1
        if q in seen:
            continue
        reps+=1
        seen.update(g.mul(g.mul(v,q),inverses[v]) for v in g.q)
        # Directly read the action on a parity basis and cross-check its
        # group-law powers using linear maps on F2.
        cols=[f.evaluate(signed_chords(g,chord,g.idx[q],generators[chosen[i][0]]))[0]
              for i in range(f.d)]
        def linear(v):
            out=0
            for i in bits(v):
                out^=cols[i]
            return out
        for i,v in enumerate(cols):
            v2=linear(v)
            v3=linear(v2)
            assert (1<<i)^v^v2^v3==0 and linear(v3)==1<<i
            norms+=1
    print(f"FORBIDDEN PARITY verified: {constants} constants, "
          f"{reps} conjugacy classes, {norms} norm-basis checks",flush=True)


def form_orbit(f, matrices):
    """Span of the Q-orbit of the square/commutator form, not the full core."""
    d=f.d
    mask=(1<<d)-1
    packed=f.square|sum(row<<((i+1)*d) for i,row in enumerate(f.cross))
    pivots={}
    queue=[]
    def add(x):
        r=x
        while r:
            i=r.bit_length()-1
            if i not in pivots:
                pivots[i]=r
                queue.append(x)
                return
            r^=pivots[i]
    def dot(x,y):
        return (x&y).bit_count()%2
    add(packed)
    for index,x in enumerate(queue,1):
        diag=x&mask
        cross=[(x>>((i+1)*d))&mask for i in range(d)]
        polar=cross.copy()
        for i,row in enumerate(cross):
            for j in bits(row):
                polar[j]^=1<<i
        for cols in matrices:
            diag_new=0
            packed_new=0
            for i,u in enumerate(cols):
                cov=sum(dot(r,u)<<k for k,r in enumerate(polar))
                diag_new|=(dot(u,diag)^
                           (sum(dot(cross[k],u) for k in bits(u))%2))<<i
                row=sum(dot(v,cov)<<j for j,v in enumerate(cols[:i]))
                packed_new|=row<<((i+1)*d)
            add(packed_new|diag_new)
        if index%100==0:
            print(f"form orbit processed {index}; rank {len(queue)}",flush=True)
    comm={}
    for x in queue:
        x >>= d
        while x:
            j=x.bit_length()-1
            if j not in comm:
                comm[j]=x
                break
            x^=comm[j]
    print(f"EXACT Q-orbit quadratic-form rank: {len(queue)};"
          f" commutator projection rank: {len(comm)}",flush=True)


def full_signature_orbit(g, f, chord, generators, chosen, outpath=None, combine=None):
    """Span of the full normalized conjugates (forms plus scalar offsets)."""
    d,n=f.d,f.n
    alg=Algebra(f)
    zero=(0,0,0,0)
    edges=[f.image[chord[e]-1] if e in chord else zero
           for e in range(3*len(g.q))]
    template=[tuple(g.walk(0,r)) for r in generators]
    parity_columns=[bytearray((n+7)//8) for _ in range(d)]
    for j,(v,*_) in enumerate(f.image):
        for i in bits(v):
            parity_columns[i][j//8]|=1<<(j%8)
    columns=[int.from_bytes(c,"little") for c in parity_columns]
    def signature(h):
        translated=[edges[3*g.idx[g.mul(h,q)]+j] for q in g.q for j in range(3)]
        raw=[]
        zvec=bytearray((n+7)//8)
        for i, r in enumerate(template):
            v=z=0
            for e,sign in r:
                u,t,m,flip=translated[e]
                z^=t^((v&m).bit_count()%2)
                if sign<0:
                    z^=flip
                v^=u
            raw.append((v,z))
            if z:
                zvec[i//8]|=1<<(i%8)
        offset=int.from_bytes(zvec,"little")
        basis=[raw[chosen[i][0]] for i in range(d)]
        masks=[alg.mask(v) for v,z in basis]
        squares=0
        pairs=0
        for i,(v,z) in enumerate(basis):
            if z:
                offset^=columns[i]
            squares|=((v&masks[i]).bit_count()%2)<<i
            for j,(u,_) in enumerate(basis[:i]):
                uv=(u&masks[i]).bit_count()%2
                vu=(v&masks[j]).bit_count()%2
                if uv:
                    offset^=columns[j]&columns[i]
                pairs|=(uv^vu)<<(i*(i-1)//2+j)
        return offset|(squares<<n)|(pairs<<(n+d))
    if combine is not None:
        # A sum of normalized signatures is again realized by a scalar
        # dual on the same parity space (with its own quadratic form).
        signature_sum = 0
        for h in combine:
            signature_sum ^= signature(h)

        def write_mask(stream, v):
            limbs = (d+63)//64
            stream.write("".join(f" {(v >> (64*k)) & ((1 << 64)-1):x}"
                                 for k in range(limbs)) + "\n")

        with open(outpath, "w") as stream:
            print("crown-central-dual-v1", d, n, file=stream)
            write_mask(stream, (signature_sum >> n) & ((1 << d)-1))
            for i in range(d):
                row = signature_sum >> (n+d+i*(i-1)//2)
                write_mask(stream, row & ((1 << i)-1))
            for i, (v, *_) in enumerate(f.image):
                print((signature_sum >> i) & 1, end="", file=stream)
                write_mask(stream, v)
        return

    basis={}
    queue=[]
    seen=set()
    def add(h):
        if h in seen:
            return
        seen.add(h)
        y=signature(h)
        while y:
            i=y.bit_length()-1
            if i not in basis:
                basis[i]=y
                queue.append(h)
                return
            y^=basis[i]
    add(g.e)
    for i,h in enumerate(queue,1):
        for v in g.right[0]:
            add(g.mul(h,g.q[v]))
        if i%10==0:
            print(f"signature orbit processed {i}; rank {len(queue)};"
                  f" {len(seen)} conjugations",flush=True)
    print(f"EXACT normalized signature orbit rank: {len(queue)};"
          f" {len(seen)} conjugations",flush=True)
    if outpath:
        with open(outpath,"w") as f:
            for h in queue:
                f.write(str(h)+"\n")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("dual")
    p.add_argument("--form-orbit", action="store_true")
    p.add_argument("--signature-orbit", metavar="BASIS_FILE")
    p.add_argument("--combine-normalized", nargs=2, metavar=("KEYS_FILE", "DUAL_OUT"),
                   help="emit a new dual from the sum of normalized conjugate signatures")
    args=p.parse_args()
    if args.combine_normalized and args.signature_orbit:
        p.error("--combine-normalized and --signature-orbit are separate passes")
    f=Dual(args.dual)
    a=Algebra(f)
    g=Crown()
    chord={e:i for i,e in enumerate(
        (e for e in range(3*len(g.q)) if e not in g.tree_edges),1)}
    assert len(chord)==f.n
    generators=[]
    for e in chord:
        v,j=divmod(e,3)
        generators.append(g.word[v]+(j+1,)+inv(g.word[g.right[v][j]]))
    chosen={}
    for i,(v,z,*_) in enumerate(f.image):
        if v.bit_count()==1:
            chosen.setdefault(v.bit_length()-1,(i,z))
    assert len(chosen)==f.d
    orbit_mode=args.form_orbit or args.signature_orbit or args.combine_normalized
    acts=[]
    for j,start in enumerate(g.right[0]):
        basis=[]
        for i in range(f.d):
            k,z=chosen[i]
            u,t=f.evaluate(signed_chords(g,chord,start,generators[k]))
            basis.append((u,t ^ z))
        act=Action(a,basis)
        if not orbit_mode and (err:=act.check()):
            print(f"NO DESCENT: marked generator {j+1}, {err}", flush=True)
            return 2
        mismatches=0
        for i,r in enumerate(generators):
            expected=act.apply(f.image[i][:2])
            actual=f.evaluate(signed_chords(g,chord,start,r))
            if (expected[0]!=actual[0] if orbit_mode else expected!=actual):
                mismatches+=1
        if mismatches:
            print(f"NO DESCENT: marked generator {j+1}, {mismatches} image mismatches", flush=True)
            return 2
        acts.append(act)
    if orbit_mode:
        print(f"PARITY ACTION verified on {f.n*3} checks",flush=True)
        verify_forbidden_parity(g,f,chord,generators,chosen)
        if args.form_orbit:
            form_orbit(f,[[v for v,z in act.basis] for act in acts])
        if args.signature_orbit:
            full_signature_orbit(g,f,chord,generators,chosen,args.signature_orbit)
        if args.combine_normalized:
            keys_file, outpath = args.combine_normalized
            with open(keys_file) as stream:
                keys = [int(s) for s in stream.read().split()]
            if not keys or any(h not in g.idx for h in keys):
                p.error("invalid crown keys")
            full_signature_orbit(g, f, chord, generators, chosen, outpath, keys)
        return 0
    print(f"DESCENT verified on {f.n*3} generator-action checks", flush=True)
    inverses={q:g_inv(g,q) for q in g.q}
    seen=set()
    tested=0
    reps=0
    for q in g.q:
        if q in seen:
            continue
        try:
            if g.forbidden_order(q)==1:
                continue
        except ValueError:
            continue
        reps+=1
        for v in g.q:
            seen.add(g.mul(g.mul(v,q),inverses[v]))
        w=g.word[g.idx[q]]
        constant=f.evaluate(signed_chords(g,chord,0,w*4))
        if constant!=(0,0):
            print(f"FAILED constant at {q}: {constant}", flush=True)
            return 3
        act=Action(a,[f.evaluate(signed_chords(g,chord,g.idx[q],generators[k]))
                      for k,_ in [chosen[i] for i in range(f.d)]])
        act=Action(a,[(u,t ^ chosen[i][1]) for i,(u,t) in enumerate(act.basis)])
        assert act.check() is None
        chain=[]
        masks=[]
        for i in range(f.d):
            u=(1<<i,0)
            seq=[u]
            for _ in range(3):
                seq.append(act.apply(seq[-1]))
            norm=(0,0)
            for v in seq:
                norm=a.mul(norm,v)
            if norm!=(0,0):
                print(f"FAILED single at {q}: {i} -> {norm}", flush=True)
                return 3
            chain.append([v for v,z in seq])
            masks.append([a.polar_mask(v) for v,z in seq])
        for i,u in enumerate(chain):
            for j,v in enumerate(masks):
                bad=0
                for k in range(4):
                    for ell in range(k+1,4):
                        bad^=(v[k]&u[ell]).bit_count()%2
                if bad:
                    print(f"FAILED pair at {q}: {i},{j}", flush=True)
                    return 3
                tested+=1
        print(f"PASS representative {q} ({reps})",flush=True)
    print(f"COMPLETE VERIFIED: {reps} representatives and {tested} basis-pair tests",flush=True)
    return 0


if __name__=="__main__":
    raise SystemExit(main())
