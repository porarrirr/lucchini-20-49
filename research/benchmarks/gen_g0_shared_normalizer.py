"""Emit normalizer equations directly over the same G0SharedData module."""
from argparse import ArgumentParser
from pathlib import Path
import hashlib

from gen_g0_shared_replay import header
from gen_g0_striped_relators import DIGEST, LETTER_INDEX, markings
from verify_crown_g0_export import Crown, load


def normal_witness(q, coc, marks, phi, m, i):
    def mul(x,y):
        return x ^ y ^ (coc[x&7][y&7] << 3)

    g, label = marks[m]
    k = q.inv(g)
    f = label[k]
    y = mul(mul(f,phi[i][k]), f ^ (coc[f&7][f&7] << 3))
    assert y&7 == (1<<i)&7
    return y >> 3


def emit(raw, b):
    assert hashlib.sha256(Path(raw).read_bytes()).hexdigest() == DIGEST
    h, gen, coc, sig, phi = load(raw)
    q = Crown(h, gen)
    marks = markings(q, gen, sig, coc)
    header(["G0SharedRouteData","Lucchini.Research.G0SharedNormalizer"])
    print("open G0SharedData G0SharedPlans Lucchini.G0SharedNormalizer")
    print(f"namespace G0NormBlock{b}")
    for m in (1,2,3):
        s = LETTER_INDEX[m]
        kj = f"(key ({s},false))"
        for i in range(38):
            a, u = (1<<i,0) if i < 3 else (0,1<<(i-3))
            y = normal_witness(q,coc,marks,phi,m,i)
            print(f"theorem n{s}_{i} : normalizerRow {kj} (table ({s},false) {h[b]}) "
                  f"(routes {kj}) shifts centers {h[b]} {a} {u} {y} := "
                  "by unfold normalizerRow; decide +kernel")
    print(f"end G0NormBlock{b}")


def assemble(raw, mark):
    assert hashlib.sha256(Path(raw).read_bytes()).hexdigest() == DIGEST
    h, gen, coc, sig, phi = load(raw)
    q = Crown(h, gen)
    marks = markings(q, gen, sig, coc)
    m = {0:3,1:1,2:2}[mark]
    header(["G0CheckedAll"] + [f"G0NormShard{i}" for i in range(60)] +
           ["Lucchini.Research.G0SharedNormalizer"])
    print("open G0SharedData G0SharedPlans G0Checked Lucchini.G0SharedNormalizer")
    print("open Lucchini.G0SharedEndpoint")
    print(f"namespace G0NormMark{mark}")
    for i in range(38):
        a, u = (1<<i,0) if i < 3 else (0,1<<(i-3))
        y = normal_witness(q,coc,marks,phi,m,i)
        kk=f"(key ({mark},false))"
        print(f"theorem row{i} (j : Nat) (hj : j ∈ complementCodes) : "
              f"normalizerRow {kk} (table ({mark},false) j) (routes {kk}) shifts centers j {a} {u} {y} := by")
        print("  change j ∈ " + str(list(h)) + " at hj")
        print("  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj")
        print("  rcases hj with " + "|".join(["rfl"]*60))
        for b in range(60):
            print(f"  · exact G0NormBlock{b}.n{mark}_{i}")
    for kind, rs in (("l",range(3)),("h",range(3,38))):
        y = [normal_witness(q,coc,marks,phi,m,i) for i in rs]
        print(f"def {kind} : Fin {len(y)} → Nat := !" + str(y))
    print(f"theorem routed : checkRoute (key ({mark},false)) "
          f"((routes (key ({mark},false))).map CachedStage.stage) = true := by decide +kernel")
    print(f"theorem normalizes : L table {mark} ∈ Subgroup.normalizer ((embedBase F).range : Set _) := by")
    print(f"  have hk : key ({mark},false) = CrownF4.crownKey (CrownF4.marks {mark}) := "
          f"CrownF4.codeMark_spec ({mark},false)")
    print("  have hr := routed")
    print("  rw [hk] at hr")
    print(f"  exact normalize_from_all_rows (CrownF4.marks {mark}) (table ({mark},false))")
    print(f"    (stripe_shape_all table masks shapes ({mark},false)) shifts centers "
          "(center_direction_all centers dirs)")
    print(f"    (routes (CrownF4.crownKey (CrownF4.marks {mark}))) (routes_valid _) hr l h")
    for kind, rs in (("l",range(3)),("h",range(3,38))):
        print("    (by intro i j hj; fin_cases i")
        for i in rs:
            print(f"        · exact row{i} j hj")
        print("    )")
    print(f"end G0NormMark{mark}")


def final_kernel():
    header(["G0NormMark0","G0NormMark1","G0NormMark2"])
    print("""open G0SharedData G0Checked G0SharedEndpoint G0CandidateKernel
namespace G0KernelVerified

theorem norms (i : Fin 3) : L table i ∈ Subgroup.normalizer ((embedBase F).range : Set _) := by
  fin_cases i
  · exact G0NormMark0.normalizes
  · exact G0NormMark1.normalizes
  · exact G0NormMark2.normalizes

theorem kernel : (project F (L table)).ker = (embedBase F).range.subgroupOf (Ext F (L table)) :=
  kernel_eq_range F (L table) (marked_right table) norms wa wb checked

theorem kernelFour (y : Ext F (L table)) (hy : project F (L table) y = 1) : y^4 = 1 :=
  kernel_pow_four F (L table) (marked_right table) norms wa wb checked
    (Lucchini.CrownG0Packing.kernel_four _ _) y hy

theorem counterexample_of_bad
    (hbad : ∀ y : Ext F (L table), (project F (L table) y)^4 = 1 →
      ¬ CrownF4.good (project F (L table) y) → y^4 = 1) :
    ¬ Kourovka.«20.49».kourovka_20_49 :=
  notKourovka_of_shared_candidate F table markRoot markOther norms wa wb checked hbad

end G0KernelVerified""")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("raw")
    p.add_argument("--block",type=int)
    p.add_argument("--mark",type=int)
    p.add_argument("--kernel",action="store_true")
    a = p.parse_args()
    if a.kernel:
        final_kernel()
    elif a.mark is not None and 0 <= a.mark <= 2:
        assemble(a.raw,a.mark)
    elif a.block is not None and 0 <= a.block < 60:
        emit(a.raw,a.block)
    else:
        p.error("choose --block [0,60), --mark [0,3), or --kernel")
