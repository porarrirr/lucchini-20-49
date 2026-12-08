"""Emit independent Lean replay modules for the 60 complement rows."""
import argparse
from pathlib import Path

ROWS = (
    65, 20, 84, 148, 212, 56, 120, 184, 248, 44, 108, 172, 236, 81, 97,
    113, 69, 21, 229, 181, 73, 217, 169, 57, 77, 157, 45, 253, 194, 210,
    226, 242, 198, 22, 166, 118, 202, 154, 106, 58, 206, 94, 46, 190, 131,
    147, 163, 179, 135, 23, 103, 247, 139, 91, 235, 59, 143, 223, 47, 127,
)
CHECKS = ("normal", "relation", "fourth", "norm")


def lean_header(imports):
    return "\n".join(
        ["module", "", *[f"public import {name}" for name in imports], "",
         "@[expose] public section", "", "namespace Lucchini.G0Replay", "",
         "open G0ChecksPlan G0CertificateEval", ""]
    ) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    args = parser.parse_args()
    args.root.mkdir(parents=True, exist_ok=True)
    for r in ROWS:
        source = lean_header(["Lucchini.Research.G0ChecksPlan"])
        source += "set_option maxRecDepth 20000\nset_option maxHeartbeats 0\n\n"
        for mode in CHECKS:
            source += f"theorem {mode}{r} : {mode}Block {r} = true := by decide +kernel\n"
        (args.root / f"Row{r}.lean").write_text(source + "\nend Lucchini.G0Replay\n")

    source = lean_header([f"Lucchini.Research.G0Replay.Row{r}" for r in ROWS])
    for mode in CHECKS:
        # Individual leaf theorems are reused. This list proof has no heavy kernel reductions.
        source += (
            f"theorem {mode}_all (r : Nat) (hr : r ∈ rowKeys) : {mode}Block r = true := by\n"
            "  simp only [rowKeys, List.mem_cons, List.not_mem_nil, or_false] at hr\n"
            "  rcases hr with " + " | ".join("rfl" for _ in ROWS) + "\n"
        )
        source += "".join(f"  · exact {mode}{r}\n" for r in ROWS) + "\n"
    source += "end Lucchini.G0Replay\n"
    (args.root / "All.lean").write_text(source)


if __name__ == "__main__":
    main()
