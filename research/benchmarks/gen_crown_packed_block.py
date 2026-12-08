"""Generate a Lean mixed-block benchmark, not proof-certified group data.

Run with PYTHONPATH pointing to Lucchini/Research in the portable replay
checkout (#93 or #137). The emitted table is recomputed from the given dual.
"""
import argparse

from check_crown_central_dual import Dual
from check_crown_dual_core import data, reps
from crown_word_lift import Crown
from verify_crown_dual_extension import Algebra, inv, signed_chords


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dual")
    parser.add_argument("orbit_key", type=int)
    parser.add_argument("--block-size", type=int, default=8)
    args = parser.parse_args()
    if args.block_size < 1:
        parser.error("--block-size must be positive")
    g, f = Crown(), Dual(args.dual)
    q, h = next(reps(g)), args.orbit_key
    chord, _, basis = data(g, f)
    alg, t = Algebra(f), g.word[g.idx[q]]
    sequence = [
        tuple(f.evaluate(signed_chords(g, chord, g.idx[h], t*k+r+inv(t*k)))[0]
              for k in range(4))
        for r in basis
    ]
    covectors = [list(map(alg.polar_mask, u)) for u in sequence]
    print("import Lucchini.Research.PackedBinaryExec")
    print("open Lucchini.PackedBinaryRows")
    print(f"-- Mixed block: forbidden representative {q}, conjugate {h}.")
    for k in range(3):
        cols = [sum(((v[k] >> i) & 1) << j for j, v in enumerate(covectors))
                for i in range(f.d)]
        print(f"def c{k} : List Nat := {cols}")
    rows = [(u1 ^ u2 ^ u3, u2 ^ u3, u3) for _, u1, u2, u3 in sequence]
    blocks = []
    for offset in range(0, len(rows), args.block_size):
        i = len(blocks)
        block = rows[offset:offset+args.block_size]
        blocks.append(f"rows{i}")
        print(f"def rows{i} : List (Nat × Nat × Nat) := [" + ",".join(map(str, block)) + "]")
        print("set_option maxRecDepth 20000 in")
        print("set_option maxHeartbeats 7000000 in")
        print(f"theorem block{i} : checkRows c0 c1 c2 rows{i} = true := by decide +kernel")
    print("def rows : List (Nat × Nat × Nat) := " + " ++ ".join(blocks))
    print("theorem representative : checkRows c0 c1 c2 rows = true := by")
    print("  simp only [rows, checkRows_append, " +
          ", ".join(f"block{i}" for i in range(len(blocks))) + ", Bool.true_and]")
    # Reject bogus output using a deliberately nonzero one-column product.
    print("example : checkRows [1] [0] [0] [(1,0,0)] = false := by decide +kernel")


if __name__ == "__main__":
    main()
