"""Emit Lean checks of actual G0 point coordinates; not normalization checks."""
import argparse
from pathlib import Path
from struct import iter_unpack


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("export")
    p.add_argument("--start", type=int, default=0)
    p.add_argument("--count", type=int, default=16)
    a = p.parse_args()
    blob = Path(a.export).read_bytes()
    if blob[:8] != b"CROWN38\0":
        p.error("wrong format")
    n, d, z, *data = (x for x, in iter_unpack("<Q", blob[8:]))
    if (n, d, z) != (15360,3,35) or len(data) != 127 + n*41:
        p.error("wrong dimensions")
    if a.start < 0 or a.count < 1 or a.start+a.count > n:
        p.error("invalid coordinate range")
    base = 127+3*n
    print("import Lucchini.Research.G0PackedCoordinate")
    print("open Lucchini.CrownG0Packing Lucchini.G0PackedCoordinate")
    print("namespace ActualG0PointReplay")
    print("def raw : Array Nat := #["+",".join(map(str,data[63:127]))+"]")
    print("def B (a b : Nat) : Nat := raw[8*a+b]?.getD 0")
    print("theorem B_ok : checkTable B = true := by decide +kernel")
    print("set_option maxRecDepth 10000")
    for q in range(a.start,a.start+a.count):
        col = [data[base+i*n+q] for i in range(38)]
        if any(x % 8 for x in col[3:]):
            p.error("non-central image found")
        pack = ",".join(f"({x%8},{x//8})" for x in col[:3])
        packed = ",".join(str(x//8) for x in col[3:])
        print(f"def low{q} : Fin 3 → Packet := ![{pack}]")
        print(f"def center{q} : Fin 35 → Nat := ![{packed}]")
        print(f"theorem pass{q} : checkPoint B (lowForms B low{q}) (List.ofFn center{q}) = true := by decide +kernel")
        print(f"def phi{q} : Kernel B B_ok →* Kernel B B_ok := pointHom B B_ok (lowForms B low{q}) center{q} pass{q}")
    print("end ActualG0PointReplay")


if __name__ == "__main__":
    main()
