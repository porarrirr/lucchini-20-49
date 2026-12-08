"""Emit shared-data, route, block and assembly modules for G0 relators."""
from argparse import ArgumentParser
from pathlib import Path
from functools import reduce
import hashlib

from gen_g0_striped_relators import (
    DIGEST, LETTER_INDEX, affine_stages, markings, root, row, short_relators,
    stage_map, stripe, word_literal,
)
from verify_crown_g0_export import Crown, load


def header(imports):
    for name in imports:
        print("import " + name)
    print("open Lucchini Lucchini.G0StripedArithmetic Lucchini.G0StripedImage")
    print("open Lucchini.G0StripedWord Lucchini.G0FastWarp Lucchini.G0CachedWarp")
    print("open Lucchini.G0SharedBlockChecks Lucchini.LabelledCayleyReplay")
    print("open Lucchini.G0FixedDirection Lucchini.G0PackedLeftWord Lucchini.PackedBinaryRows")
    print("set_option maxRecDepth 16000")
    print("set_option maxHeartbeats 60000000")
    print()


def arr(it):
    return "#[" + ",".join(it) + "]"


def literal_group(h, coc, marks, phi):
    header(["Lucchini.Research.G0SharedBlockChecks"])
    print("namespace G0SharedData")
    print("def codes : Array Nat := " + arr(map(str, h)))
    print("def blockIdx (c : Nat) : Nat := (codes.toList.idxOf c)")
    print("def recorded : Array Nat := " + arr(str(x) for r in coc for x in r))
    print("theorem actualRankOne : ∀ a b : Fin 8, recorded[8*a.val+b.val]?.getD 0 = "
          "rankCocycle a.val b.val := by decide +kernel")
    print("def key : Letter (Fin 3) → Key := CrownF4.codeMark")
    print("def g : Letter (Fin 3) → CrownF4.Q := signed CrownF4.marks")
    print("theorem key_eq : key = CrownF4.crownKey ∘ g := funext CrownF4.codeMark_spec")
    order = [3, -3, 1, -1, 2, -2]
    print("def stripes : Array (Array Stripe) := #[")
    for a in order:
        f = marks[a][1]
        print("  " + arr(stripe(f[i:i+256]) for i in range(0,15360,256)) + ",")
    print("]")
    print("def smallMasks : Array (Array (Array Nat)) := #[")
    for a in order:
        f = marks[a][1]
        print("  " + arr(arr(hex(sum((v >> j & 1) << k for k,v in enumerate(f[i:i+256])))
                            for j in range(3)) for i in range(0,15360,256)) + ",")
    print("]")
    print("def cols : Array (Array Nat) := #[")
    for i in range(0,15360,256):
        print("  " + arr(hex(row(x >> 3 for x in col[i:i+256])) for col in phi) + ",")
    print("]")
    print("""def index (i : Letter (Fin 3)) : Nat := 2*i.1.val+i.2.toNat
def table (i : Letter (Fin 3)) (u : Nat) : Stripe :=
  ((stripes[index i]?.getD #[])[blockIdx u]?.getD zeroStripe)
def masks (i : Letter (Fin 3)) (u : Nat) (j : Fin 3) : Nat :=
  (((smallMasks[index i]?.getD #[])[blockIdx u]?.getD #[])[j.val]?.getD 0)
def shifts (u : Nat) (j : Fin 3) : Nat := ((cols[blockIdx u]?.getD #[])[j.val]?.getD 0)
def centers (u : Nat) (j : Fin 35) : Nat := ((cols[blockIdx u]?.getD #[])[j.val+3]?.getD 0)
end G0SharedData""")


def route_plans(q, marks, coc, rels):
    header(["G0SharedData"])
    print("namespace G0SharedPlans")
    print("open G0SharedData")
    suffixes = set()
    for w in rels:
        suf = 0
        for a in reversed(w):
            suffixes.add(suf)
            suf = q.mul(marks[a][0], suf)
    programs = {g: affine_stages(q, g) for g in sorted(suffixes)}
    stages = {op: j+1 for j, op in enumerate(sorted({op for p in programs.values() for op in p}))}
    print("def s0 : CachedStage := ⟨⟨0,0,0⟩,0,0,repeat35 topSlot 256⟩")
    for op, j in stages.items():
        dis = [stage_map(op, i)-i for i in range(256)]
        d = max(dis)
        up, down = [sum(1 << i for i, a in enumerate(dis) if a == k) for k in (d, -d)]
        masks = [row((1 << 35)-1 if a == k else 0 for a in dis) for k in (d, -d, 0)]
        print(f"def s{j} : CachedStage := ⟨⟨{d},{hex(up)},{hex(down)}⟩,"
              + ",".join(map(hex,masks)) + "⟩")
    for j in range(len(stages)+1):
        print(f"theorem stage{j} : s{j}.Valid := by refine ⟨?_,?_,?_⟩ <;> decide +kernel")
    print("def choose (j : Nat) : CachedStage := match j with")
    for j in range(1,len(stages)+1):
        print(f"  | {j} => s{j}")
    print("  | _ => s0")
    print("theorem choose_valid (j : Nat) : (choose j).Valid := by")
    print("  unfold choose")
    print("  split")
    for j in [*range(1,len(stages)+1),0]:
        print(f"  · exact stage{j}")
    print("def ids (k : Key) : List Nat := match k with")
    for g, prog in programs.items():
        j, t = divmod(g, 256)
        print(f"  | ({t},{q.h[j]}) => [" + ",".join(str(stages[op]) for op in prog) + "]")
    print("  | _ => []")
    print("""def routes (k : Key) : List CachedStage := (ids k).map choose
theorem routes_valid (k : Key) (s : CachedStage) (hs : s ∈ routes k) : s.Valid := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  exact choose_valid i""")
    for i,w in enumerate(rels):
        witness = root(q, marks, coc, w)
        print(f"def w{i} : List (Letter (Fin 3)) := {word_literal(w)}")
        print(f"def a{i} : Nat := {witness&7}")
        print(f"def u{i} : Nat := {witness>>3}")
    print("end G0SharedPlans")


def route_checks():
    header(["G0SharedRouteData"])
    print("open G0SharedData G0SharedPlans")
    print("namespace G0SharedRouteChecks")
    for i in range(48):
        print(f"theorem route{i} : (routesOK key (fun k => (routes k).map CachedStage.stage) "
              f"(CrownF4.crownKey 1) w{i}).2 = true := by decide +kernel")
    print("end G0SharedRouteChecks")


def block_proofs(h, sequence, offset=0, limit=48):
    header(["G0SharedRouteData","Lucchini.Research.G0SharedSigned"])
    print("open G0SharedData G0SharedPlans Lucchini.G0SharedSigned")
    for b in sequence:
        j = h[b]
        print(f"namespace G0Block{b}")
        if offset == 0:
            for n in range(6):
                a, neg = n//2, str(bool(n%2)).lower()
                print(f"theorem valid{n} : planeShape (table ({a},{neg}) {j}) (masks ({a},{neg}) {j}) := "
                      f"by refine ⟨?_,?_,?_⟩ <;> decide +kernel")
            print(f"theorem dir : combine markedDirection (List.ofFn (centers {j})) = "
                  "repeat35 markedDirection 256 := by decide +kernel")
            for l in range(3):
                print(f"theorem inv{l} : table ({l},true) {j} = "
                      f"stripeInv (warpCached (routes (key ({l},true))) "
                      f"(table ({l},false) (CrownF4.mulKey (key ({l},true)) (0,{j})).2)) "
                      ":= by decide +kernel")
        for i in range(offset,limit):
            print(f"theorem bound{i} : evalCached key table routes {j} w{i} = "
                  f"(CrownF4.crownKey 1, imageStripe (shifts {j}) (centers {j}) a{i} u{i}) "
                  ":= by decide +kernel")
        print(f"end G0Block{b}")


def subset_choices(q, marks):
    def qword(w):
        return reduce(q.mul, (marks[a][0] for a in w), 0)

    levels = ((), (1,), (2,), (-2,), (1,2), (1,-2), (2,2), (1,2,2))
    tr = [w+(3,)+tuple(-a for a in reversed(w)) for w in levels]
    indices = {0: []}
    for i,w in enumerate(tr):
        indices.update({v ^ qword(w): s+[i] for v,s in indices.copy().items()})
    assert len(indices) == 256
    return [[indices[qword((a,)+w+(-a,))] for w in tr] for a in (1,2)]


def assembly(h, q, marks, limit=48):
    header(["G0SharedRouteChecks","Lucchini.Research.G0SharedEndpoint"] + ["G0Shard" + str(i) for i in range(60)])
    print("open G0SharedData G0SharedPlans G0SharedRouteChecks Lucchini.G0SharedSigned")
    print("namespace G0Checked")
    print("theorem shapes (a : Letter (Fin 3)) (j : Nat) (hj : j ∈ complementCodes) : "
          "planeShape (table a j) (masks a j) := by")
    print("  change j ∈ " + str(list(h)) + " at hj")
    print("  rcases a with ⟨a,b⟩")
    print("  fin_cases a <;> cases b <;>")
    print("    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj")
    print("  all_goals rcases hj with " + "|".join(["rfl"]*60))
    for n in range(6):
        for b in range(60):
            print(f"  · exact G0Block{b}.valid{n}")
    print("theorem dirs (j : Nat) (hj : j ∈ complementCodes) : combine markedDirection "
          "(List.ofFn (centers j)) = repeat35 markedDirection 256 := by")
    print("  change j ∈ " + str(list(h)) + " at hj")
    print("  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj")
    print("  rcases hj with " + "|".join(["rfl"]*60))
    for b in range(60):
        print(f"  · exact G0Block{b}.dir")
    print("def F := coord shifts centers (center_direction_all centers dirs)")
    print("theorem inverses (a : Fin 3) (j : Nat) (hj : j ∈ complementCodes) : "
          "table (a,true) j = stripeInv (warpCached (routes (key (a,true))) "
          "(table (a,false) (CrownF4.mulKey (key (a,true)) (0,j)).2)) := by")
    print("  change j ∈ " + str(list(h)) + " at hj")
    print("  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj")
    print("  fin_cases a <;> rcases hj with " + "|".join(["rfl"]*60))
    for l in range(3):
        for b in range(60):
            print(f"  · exact G0Block{b}.inv{l}")
    print("theorem negRoute (a : Fin 3) : let k := key (a,true); "
          "checkRoute k ((routes k).map CachedStage.stage) = true := by")
    print("  fin_cases a <;> decide +kernel")
    print("""theorem keyInv (a : Fin 3) : key (a,true) = CrownF4.crownKey (CrownF4.marks a)⁻¹ :=
  congrFun key_eq (a,true)
theorem invSpec (l : Letter (Fin 3)) :
    WreathLeftCoordinate.ofLeft (signed CrownF4.marks l) (fun q =>
      G0PackedCoordinate.readPacket rankCocycle checkRank (labels table l (CrownF4.crownKey q))) =
      signed (markedLift CrownF4.marks table) l :=
  signed_lift_spec CrownF4.marks table
    (stripe_shape_all table masks shapes) routes routes_valid
    (fun a => by simpa only [← keyInv a] using negRoute a)
    (fun a j hj => by simpa only [← keyInv a] using inverses a j hj) l""")
    for i in range(limit):
        print(f"theorem observed{i} (j : Nat) (hj : j ∈ complementCodes) : "
              f"(evalCached key table routes j w{i}).2 = imageStripe (shifts j) (centers j) a{i} u{i} := by")
        print("  change j ∈ " + str(list(h)) + " at hj")
        print("  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj")
        print("  rcases hj with " + "|".join(["rfl"]*60))
        for b in range(60):
            print(f"  · exact congrArg Prod.snd G0Block{b}.bound{i}")
        print(f"theorem relation{i} : word rankCocycle checkRank g CrownF4.crownKey (labels table) w{i} "
              "∈ (embedBase F).range := by")
        print(f"  have hR := route{i}")
        print(f"  have he := congrArg Prod.fst G0Block0.bound{i}")
        print(f"  have hc := observed{i}")
        print("  rw [key_eq] at hR he hc")
        print("  have hT := stripe_shape_all table masks shapes")
        print("  exact mem_base_of_cached g table hT shifts centers (center_direction_all centers dirs)")
        print(f"    w{i} a{i} u{i} (by decide) routes routes_valid hR")
        print("    (right_of_cached_identity g table hT routes routes_valid _ hR he) hc")
        print(f"theorem markedRelation{i} : (w{i}.map (signed (markedLift CrownF4.marks table))).prod "
              "∈ (embedBase F).range := by")
        print(f"  rw [← signed_word_spec CrownF4.marks table invSpec]")
        print(f"  exact relation{i}")
    if limit == 48:
        print("open Lucchini.G0ShortWordBridge Lucchini.G0SharedEndpoint")
        wa,wb = subset_choices(q,marks)
        print("def wa : Fin 8 → List (Fin 8) := ![" + ",".join(str(w) for w in wa) + "]")
        print("def wb : Fin 8 → List (Fin 8) := ![" + ",".join(str(w) for w in wb) + "]")
        print("theorem wordShapes (P : List G0ShortWordBridge.L → Prop)")
        for i in range(4,48):
            print(f"    (h{i} : P w{i})")
        print("""    : (∀ i j : Fin 8, i < j → P (commWord i j)) ∧
      (∀ i : Fin 8, P (conjWord Lucchini.G0ShortWordBridge.a i (wa i))) ∧
      (∀ i : Fin 8, P (conjWord Lucchini.G0ShortWordBridge.b i (wb i))) := by
  refine ⟨?_,?_,?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> try exact (not_lt_of_ge (by decide) h).elim""")
        for k,(i,j) in enumerate(((i,j) for i in range(8) for j in range(i+1,8)),4):
            print(f"    · change P (commWord {i} {j})")
            print(f"      rw [← show w{k} = commWord {i} {j} from rfl]")
            print(f"      exact h{k}")
        for letter, start in (("Lucchini.G0ShortWordBridge.a",32),
                              ("Lucchini.G0ShortWordBridge.b",40)):
            selector = "wa" if start == 32 else "wb"
            print("  · intro i; fin_cases i")
            for i in range(8):
                k=start+i
                print(f"    · change P (conjWord {letter} {i} ({selector} {i}))")
                print(f"      rw [← show w{k} = conjWord {letter} {i} ({selector} {i}) from rfl]")
                print(f"      exact h{k}")
        print("theorem checked : CheckedWords (embedBase F).range (G0SharedEndpoint.L table) wa wb := by")
        print("  have h := wordShapes (fun w => evaluate (G0SharedEndpoint.L table) w ∈ (embedBase F).range)")
        for start in range(4,48,6):
            print("    " + " ".join(f"markedRelation{i}" for i in range(start,min(start+6,48))))
        print("  exact ⟨markedRelation0,markedRelation1,markedRelation2,markedRelation3,h.1,h.2.1,h.2.2⟩")
        print("""theorem markRoot : labels table (0,false) (0,65) = (0,0) := by decide +kernel
theorem markOther : (labels table (0,false) (65,65)).1 = 2 := by decide +kernel
theorem orderWitness : orderOf (G0SharedEndpoint.L table 0) = 8 := marked_order_eight table markRoot markOther""")
    print("end G0Checked")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("raw")
    p.add_argument("mode", choices=["data","plans","routes","block","assemble"])
    p.add_argument("--block", type=int, default=0)
    p.add_argument("--count", type=int, default=48)
    a = p.parse_args()
    if not 0 <= a.block < 60 or not 0 < a.count <= 48:
        p.error("out of range")
    assert hashlib.sha256(Path(a.raw).read_bytes()).hexdigest() == DIGEST
    h, gen, coc, sig, phi = load(a.raw)
    q = Crown(h, gen)
    marks = markings(q, gen, sig, coc)
    rels = short_relators(q, marks)
    if a.mode == "data":
        literal_group(h,coc,marks,phi)
    elif a.mode == "plans":
        route_plans(q,marks,coc,rels)
    elif a.mode == "routes":
        route_checks()
    elif a.mode == "block":
        block_proofs(h,[a.block],limit=a.count)
    else:
        assembly(h,q,marks,limit=a.count)


if __name__ == "__main__":
    main()
