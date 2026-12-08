"""Generate certificates linking G0 BAD fourth powers to the shared label table."""
from argparse import ArgumentParser
from pathlib import Path
import hashlib
from gen_g0_shared_replay import header
from gen_g0_striped_relators import DIGEST, affine_stages, markings, row, stage_map, word_literal
from verify_crown_g0_export import Crown,load

CODES = (23713513,23828329,3859930,6206878,3044794,42649,3778229,2849689,
         3520934,1549979,11986853,3042169,11434425,1686394,2022106,8022885,
         10397401,3857113,15638121,10204853,3567214)

def lit(q,k):
    h,v=divmod(k,256)
    return f"({v},{q.h[h]})"

def data(q,marks):
    ws=[tuple(x for i in range(13) if (x:=code>>(2*i)&3)) for code in CODES]
    triples=[]; suffixes=set()
    for w in ws:
        g=0
        for a in reversed(w):
            suffixes.add(g)
            g=q.mul(marks[a][0],g)
        p2=q.mul(g,g)
        p3=q.mul(g,p2)
        assert q.mul(g,p3)==0
        triples.append((g,p2,p3))
        suffixes.update((g,p2,p3))
    assert [p for p,_,_ in triples]==q.bad_reps()
    return ws,triples,suffixes

def plan(q,ws,triples,suffixes):
    header(["G0SharedData","Lucchini.Research.G0BadBlock"])
    print("namespace G0BadPlan")
    print("open G0SharedData G0BadBlock")
    programs = {k: affine_stages(q,k) for k in sorted(suffixes)}
    ops=sorted({op for p in programs.values() for op in p})
    stages={op:i+1 for i,op in enumerate(ops)}
    print("def s0 : CachedStage := ⟨⟨0,0,0⟩,0,0,repeat35 topSlot 256⟩")
    for op,j in stages.items():
        dis=[stage_map(op,i)-i for i in range(256)]
        d=max(dis)
        ud=[sum(1<<i for i,a in enumerate(dis) if a==k) for k in (d,-d)]
        z=[row((1<<35)-1 if a==k else 0 for a in dis) for k in (d,-d,0)]
        print(f"def s{j} : CachedStage := ⟨⟨{d},{hex(ud[0])},{hex(ud[1])}⟩,"
              +",".join(map(hex,z))+"⟩")
    for j in range(len(stages)+1):
        print(f"theorem ok{j} : s{j}.Valid := by refine ⟨?_,?_,?_⟩ <;> decide +kernel")
    print("def choose (j : Nat) : CachedStage := match j with")
    for j in range(1,len(stages)+1):
        print(f"  | {j} => s{j}")
    print("  | _ => s0")
    print("theorem choose_valid (j : Nat) : (choose j).Valid := by")
    print("  unfold choose")
    print("  split")
    for j in [*range(1,len(stages)+1),0]:
        print(f"  · exact ok{j}")
    print("def ids (k : Key) : List Nat := match k with")
    for k,ops in programs.items():
        print(f"  | {lit(q,k)} => ["+",".join(str(stages[op]) for op in ops)+"]")
    print("  | _ => []")
    print("""def R (k : Key) : List CachedStage := (ids k).map choose
theorem R_valid (k : Key) (s : CachedStage) (hs : s ∈ R k) : s.Valid := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  exact choose_valid i""")
    for j,(w,ks) in enumerate(zip(ws,triples)):
        print(f"def w{j} : List (Letter (Fin 3)) := {word_literal(w)}")
        print(f"def row{j} (u : Nat) : Stripe := (evalCached key table R u w{j}).2")
        names=[f"p{e}_{j}" for e in (1,2,3)]
        for k,n in zip(ks,names):
            print(f"def {n} : Key := {lit(q,k)}")
        print(f"def test{j} (u : Nat) : Bool := "
              f"blockOK R row{j} shifts centers {' '.join(names)} u")
    print("end G0BadPlan")

def blocks(q,block):
    header(["G0BadPlanData"])
    print("open G0BadPlan")
    print(f"namespace G0BadB{block}")
    for i in range(21):
        print(f"theorem cert{i} : test{i} {q.h[block]} = true := by decide +kernel")
    print(f"end G0BadB{block}")

def checks(first,last):
    header(["G0BadPlanData"])
    print("open G0SharedData G0BadPlan")
    print("namespace G0BadPlan")
    for i in range(first,last):
        print(f"theorem route{i} : (routesOK key (fun k => (R k).map CachedStage.stage) "
              f"(CrownF4.crownKey 1) w{i}).2 = true := by decide +kernel")
        for e in (1,2,3):
            k=f"p{e}_{i}"
            print(f"theorem phase{e}_{i} : checkRoute {k} ((R {k}).map CachedStage.stage) = true := by decide +kernel")
    print("end G0BadPlan")

def assemble(q):
    imports = ["G0KernelVerified", "Lucchini.Research.G0BadRepresentative",
               "Lucchini.Research.G0BadOrbitCoverVerified"]
    imports += [f"G0BadChecks{i}" for i in range(7)] + [f"G0BadB{i}" for i in range(60)]
    header(imports)
    print("""open G0SharedData G0Checked G0BadPlan G0KernelVerified
open G0CandidateKernel G0SharedEndpoint G0BadOrbitCover G0BadRepresentative
namespace G0BadFinal

theorem keySigned : key = CrownF4.crownKey ∘ signed CrownF4.marks := key_eq
""")
    for j in range(21):
        print(f"""theorem cover{j} (u : Nat) (hu : u ∈ complementCodes) : test{j} u = true := by
  change u ∈ {q.h} at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with {"|".join(["rfl"]*60)}""")
        for i in range(60):
            print(f"  · exact G0BadB{i}.cert{j}")
        print(f"""theorem k1_{j} : CrownF4.crownKey (evalWord 13 (coverRep {j})) = p1_{j} := by
  rw [evalWord_key]
  decide +kernel
theorem k2_{j} : CrownF4.crownKey ((evalWord 13 (coverRep {j}))^2) = p2_{j} := by
  rw [pow_two,← CrownF4.mulKey_spec,k1_{j}]
  decide +kernel
theorem k3_{j} : CrownF4.crownKey ((evalWord 13 (coverRep {j}))^3) = p3_{j} := by
  rw [show (3:Nat) = 2+1 by decide,pow_succ,← CrownF4.mulKey_spec,k2_{j},k1_{j}]
  decide +kernel
theorem p4_{j} : (evalWord 13 (coverRep {j}))^4 = 1 := by
  apply CrownF4.crownKey_injective
  rw [← CrownF4.fourthKey_spec,k1_{j}]
  decide +kernel
theorem norm{j} (y : Ext F (L table))
    (hy : project F (L table) y = evalWord 13 (coverRep {j})) : y^4 = 1 := by
  refine representative_four R R_valid table (stripe_shape_all table masks shapes) invSpec
    shifts centers (center_direction_all centers dirs) G0KernelVerified.kernel
    13 (coverRep {j}) w{j} (by decide +kernel) p4_{j} ?_ ?_ ?_ ?_ ?_ y hy
  · unfold G0BadBlockSound.RouteOK
    rw [k1_{j}]
    exact phase1_{j}
  · unfold G0BadBlockSound.RouteOK
    rw [k2_{j}]
    exact phase2_{j}
  · unfold G0BadBlockSound.RouteOK
    rw [k3_{j}]
    exact phase3_{j}
  · rw [← keySigned]
    exact G0BadPlan.route{j}
  · intro u hu
    rw [← keySigned,k1_{j},k2_{j},k3_{j}]
    exact cover{j} u hu""")
    print("""theorem allLifts (j : Nat) (hj : j < 21) (y : Ext F (L table))
    (hy : project F (L table) y = evalWord 13 (coverRep j)) : y^4 = 1 := by
  interval_cases j""")
    for j in range(21):
        print(f"  · exact norm{j} y hy")
    print("""
-- Unconditional endpoint of the generated, kernel-checked replay.
theorem counterexample : ¬ Kourovka.«20.49».kourovka_20_49 := by
  apply G0KernelVerified.counterexample_of_bad
  intro y hy hn
  let p := project F (L table)
  by_cases h1 : p y = 1
  · exact kernelFour y h1
  · exact pow_four_of_cover p (project_surjective F (L table) (marked_right table))
      coverRep y allLifts (closedCover (p y) h1 ⟨hy,hn⟩)

#print axioms counterexample
end G0BadFinal""")

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("raw",type=Path)
    p.add_argument("mode",choices=["plan","block","check","assemble"])
    p.add_argument("--block",type=int,default=0)
    p.add_argument("--first",type=int,default=0)
    p.add_argument("--last",type=int,default=21)
    a=p.parse_args()
    assert hashlib.sha256(a.raw.read_bytes()).hexdigest()==DIGEST
    h,g,c,s,_=load(a.raw)
    q=Crown(h,g)
    if a.mode=="plan":
        plan(q,*data(q,markings(q,g,s,c)))
    elif a.mode=="block":
        blocks(q,a.block)
    elif a.mode=="check":
        checks(a.first,a.last)
    else:
        assemble(q)
if __name__=="__main__":
    main()
