"""Emit linked normalizer tests sharing the same wide integers."""
from argparse import ArgumentParser
from verify_crown_g0_export import Crown, load


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("export")
    p.add_argument("--mark", type=int, choices=range(3), default=0)
    p.add_argument("--start", type=int, default=12)
    p.add_argument("--count", type=int, default=1)
    args = p.parse_args()
    if not 0 <= args.start < args.start+args.count <= 60:
        p.error("bad complement index")
    h, gen, coc, sigma, phi = load(args.export)
    q = Crown(h, gen)
    g, lab = gen[args.mark], sigma[args.mark]
    step = q.shift(g)
    root = q.inv(g)
    if any(col[0] != 1<<i or any((v&7) != ((1<<i)&7) for v in col) for i,col in enumerate(phi)):
        p.error("export is not parity fixing")
    act = []
    for col in phi:
        v = col[root]
        s,a = lab[root]&7, v&7
        act.append((a, (v>>3)^coc[s][a]^coc[a][s]))
    print("import Lucchini.Research.G0WideLane")
    print("open Lucchini.G0PackedLeftWord Lucchini.G0WideLane Lucchini.G0PackedNormalizer Lucchini.CrownF4")
    print("namespace ActualG0Spread")
    print("set_option maxRecDepth 16000")
    print(f"def gKey : Nat × Nat := ({g%256},{h[g//256]})")
    print("def cocycle : Array Nat := #[" + ",".join(str(v) for row in coc for v in row) + "]")
    print("def B (a b : Nat) : Nat := cocycle[8*a+b]?.getD 0")
    for k in range(args.start,args.start+args.count):
        start = 256*k
        vertices = range(start,start+256)
        kh = step[start]//256
        print(f"theorem keyof{k} : (mulKey gKey (0,{h[k]})).2 = {h[kh]} := by decide +kernel")
        for startcol in range(0,38,8):
            cols=phi[startcol:startcol+8]
            def pack_wide(vs):
                return sum((col[v]>>3) << (280*i+35*j) for i,v in enumerate(vs) for j,col in enumerate(cols))
            for label,vs in (("base",vertices),("src",range(256*kh,256*(kh+1))),("dst",map(step.__getitem__,vertices))):
                print(f"def {label}{k}_{startcol} : Nat := 0x{pack_wide(vs):x}")
            print("set_option maxHeartbeats 12000000 in")
            print(f"theorem shift{k}_{startcol} : warp280 gKey src{k}_{startcol} = dst{k}_{startcol} := by decide +kernel")
        def lane(i):
            return f"spreadLane dst{k}_{8*(i//8)} {i%8} 256"
        print(f"def shiftedL{k} : List Nat := [" + ",".join(lane(i) for i in range(3)) + "]")
        print(f"def shiftedZ{k} : List Nat := [" + ",".join(lane(i) for i in range(3,38)) + "]")
        low = sum((lab[v]&7) << (280*i) for i,v in enumerate(vertices))
        print(f"def markLow{k} : Nat := 0x{low:x}")
        for a in (0,1,2,4):
            # Check these once rather than re-evaluate the full correction
            # inside every large basis test.
            val = sum((coc[lab[v]&7][a]^coc[a][lab[v]&7]) << (280*i) for i,v in enumerate(vertices))
            print(f"def corr{k}_{a} : Nat := 0x{val:x}")
            print("set_option maxHeartbeats 12000000 in")
            print(f"theorem correction{k}_{a} : correction280 B markLow{k} {a} 256 = corr{k}_{a} := by decide +kernel")
        for i,(a,u) in enumerate(act):
            print("set_option maxHeartbeats 12000000 in")
            print(f"theorem test{k}_{i} : spreadLane base{k}_{8*(i//8)} {i%8} 256 = highImage shiftedL{k} shiftedZ{k} {a} {u} ^^^ corr{k}_{a} := by decide +kernel")
    print("end ActualG0Spread")


if __name__ == "__main__":
    main()
