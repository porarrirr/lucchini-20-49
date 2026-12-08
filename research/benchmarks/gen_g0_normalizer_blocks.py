"""Emit packed G0 normalizer equations, split by mark and complement block.

The #153 replay checkout supplies the independent crown arithmetic.
The emitted equations do not by themselves bind shifted arrays to
a Lean implementation of the crown permutation.
"""
from argparse import ArgumentParser

from verify_crown_g0_export import Crown, load


def pack(vals):
    return sum(a << (35*i) for i,a in enumerate(vals))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("export")
    p.add_argument("--mark", type=int, choices=range(3), default=0)
    p.add_argument("--start", type=int, default=0)
    p.add_argument("--count", type=int, default=1)
    p.add_argument("--bind-shifts", action="store_true", help="also check shifted-column packing against the crown key operation")
    p.add_argument("--wide-shifts", action="store_true", help="pack eight center lanes per checked permutation")
    p.add_argument("--link-lanes", action="store_true", help="also check lane-major/vertex-major binding (slower)")
    a = p.parse_args()
    if a.link_lanes:
        a.wide_shifts = True
    if a.wide_shifts:
        a.bind_shifts = True
    if not 0 <= a.start < a.start+a.count <= 60:
        p.error("invalid block range")
    h, gen, coc, sigma, phi = load(a.export)
    group = Crown(h,gen)
    g, lab = gen[a.mark], sigma[a.mark]
    sh = group.shift(g)
    root = group.inv(g)
    need_basis = all(col[0] == 1<<i and all((v&7) == ((1<<i)&7) for v in col)
                     for i,col in enumerate(phi))
    if not need_basis:
        p.error("unexpected basis parity")
    mark_low = lab[root] & 7
    action = []
    for i,col in enumerate(phi):
        y = col[root]
        parity = y&7
        corrected = (y>>3)^coc[mark_low][parity]^coc[parity][mark_low]
        action.append((parity,corrected))

    print("import Lucchini.Research.G0PackedLeftWord" if a.bind_shifts else "import Lucchini.Research.G0PackedNormalizer")
    print("namespace ActualG0NormalizerBlock")
    print("open Lucchini.G0PackedNormalizer")
    print("set_option maxRecDepth 10000")
    if a.bind_shifts:
        print("open Lucchini.G0PackedLeftWord Lucchini.CrownF4")
        print(f"def gKey : Nat × Nat := ({g%256},{h[g//256]})")
        print("def cocycle : Array Nat := #[" + ",".join(str(v) for row in coc for v in row) + "]")
        print("def B (a b : Nat) : Nat := cocycle[8*a+b]?.getD 0")
    for k in range(a.start,a.start+a.count):
        start = 256*k
        span = range(start,start+256)
        shift_names = []
        if a.bind_shifts:
            kh = sh[start]//256
            print(f"theorem hkey{k} : (mulKey gKey (0,{h[k]})).2 = {h[kh]} := by decide +kernel")
            print(f"def liftlow{k} : Nat := 0x{pack(lab[q]&7 for q in span):x}")
            for parity in (0,1,2,4):
                value=pack(coc[lab[q]&7][parity]^coc[parity][lab[q]&7] for q in span)
                print("set_option maxHeartbeats 12000000 in")
                print(f"theorem corr{k}_{parity} : correction35 B liftlow{k} {parity} = 0x{value:x} := by decide +kernel")
        for i,col in enumerate(phi):
            name = f"b{k}_{i}"
            shift_names.append(name)
            print(f"def {name} : Nat := 0x{pack(col[sh[q]]>>3 for q in span):x}")
            if a.bind_shifts and not a.wide_shifts:
                srcval = pack(col[q]>>3 for q in range(256*kh,256*(kh+1)))
                print("set_option maxHeartbeats 12000000 in")
                print(f"theorem shift{k}_{i} : warp35 gKey 0x{srcval:x} = {name} := by decide +kernel")
        if a.wide_shifts:
            for startcol in range(0,38,8):
                cols = phi[startcol:startcol+8]
                def pack_wide(vertices):
                    return sum((col[q]>>3) << (280*i+35*j)
                               for i,q in enumerate(vertices) for j,col in enumerate(cols))
                source = pack_wide(range(256*kh,256*(kh+1)))
                target = pack_wide(sh[q] for q in span)
                print("set_option maxHeartbeats 12000000 in")
                print(f"theorem wide{k}_{startcol} : warp280 gKey 0x{source:x} = 0x{target:x} := by decide +kernel")
                if a.link_lanes:
                    actual = pack_wide(span)
                    print(f"def now{k}_{startcol} : Nat := 0x{actual:x}")
                    print(f"def shifted{k}_{startcol} : Nat := 0x{target:x}")
                    for j in range(len(cols)):
                        print("set_option maxHeartbeats 12000000 in")
                        print(f"theorem lane{k}_{startcol+j} : narrow280 shifted{k}_{startcol} {j} = b{k}_{startcol+j} := by decide +kernel")
        print(f"def shifts{k} : List Nat := [{','.join(shift_names[:3])}]")
        print(f"def center{k} : List Nat := [{','.join(shift_names[3:])}]")
        for i,(lo,hi) in enumerate(action):
            val = pack(phi[i][q]>>3 for q in span)
            corr = pack(coc[lab[q]&7][lo]^coc[lo][lab[q]&7] for q in span)
            print(f"set_option maxHeartbeats 12000000 in")
            print(f"theorem block{k}_{i} : 0x{val:x} = highImage shifts{k} center{k} {lo} {hi} ^^^ 0x{corr:x} := by decide +kernel")
            if a.link_lanes:
                print("set_option maxHeartbeats 12000000 in")
                print(f"theorem base_lane{k}_{i} : narrow280 now{k}_{8*(i//8)} {i%8} = 0x{val:x} := by decide +kernel")
    print("end ActualG0NormalizerBlock")


if __name__ == "__main__":
    main()
