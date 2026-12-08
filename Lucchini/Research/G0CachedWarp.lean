import Lucchini.Research.G0FastWarp
import Lucchini.Research.G0StripedImage

namespace Lucchini.G0CachedWarp

open G0FastWarp G0StripedArithmetic G0StripedWord G0StripedImage G0PackedLeftWord
  G0PackedCoordinate G0FixedDirection CrownG0Packing

structure CachedStage where
  stage : Stage
  upMask : Nat
  downMask : Nat
  keepMask : Nat

def CachedStage.Valid (x : CachedStage) : Prop :=
  x.upMask = selectMask x.stage 0 ∧ x.downMask = selectMask x.stage 1 ∧
    x.keepMask = selectMask x.stage 2

def CachedStage.apply (s : CachedStage) (x : Nat) : Nat :=
  (s.upMask &&& (x >>> (35*s.stage.distance))) |||
  (s.downMask &&& (x <<< (35*s.stage.distance))) ||| (s.keepMask &&& x)

theorem cachedStage_eq (s : CachedStage) (h : s.Valid) (x : Nat) :
    s.apply x = runStage s.stage x := by
  simp only [CachedStage.apply, runStage, h.1,h.2.1,h.2.2]

def runCached : List CachedStage → Nat → Nat
  | [], x => x
  | s::ss, x => s.apply (runCached ss x)

theorem runCached_eq (ss : List CachedStage) (h : ∀ s ∈ ss, CachedStage.Valid s) (x : Nat) :
    runCached ss x = runProgram (ss.map CachedStage.stage) x := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [runCached, cachedStage_eq s (h _ (List.mem_cons_self)), List.map_cons, runProgram,
      ih (fun z hz => h _ (List.mem_cons_of_mem _ hz))]

def warpCached (p : List CachedStage) (s : Stripe) : Stripe :=
  ⟨runCached p s.bit0,runCached p s.bit1,runCached p s.bit2,runCached p s.high⟩

theorem warpCached_eq (p : List CachedStage) (h : ∀ s ∈ p, CachedStage.Valid s) (s : Stripe) :
    warpCached p s = programStripe (p.map CachedStage.stage) s := by
  simp only [warpCached,programStripe,runCached_eq p h]

variable {I : Type*}

def evalCached (g : I → Key) (T : I → Nat → Stripe) (R : Key → List CachedStage) (u : Nat) :
    List I → Key × Stripe
  | [] => (CrownF4.crownKey 1, zeroStripe)
  | a::w =>
    let r := evalCached g T R u w
    let t := T a (CrownF4.mulKey r.1 (0,u)).2
    (CrownF4.mulKey (g a) r.1, stripeMul (warpCached (R r.1) t) r.2 256)

theorem evalCached_eq (g : I → Key) (T : I → Nat → Stripe) (R : Key → List CachedStage)
    (h : ∀ k s, s ∈ R k → CachedStage.Valid s) (u : Nat) (w : List I) :
    evalCached g T R u w = evalFast g T (fun k => (R k).map CachedStage.stage) u w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [evalCached,evalFast,ih,warpCached_eq _ (h _)]

/-- Drop-in kernel membership rule for the fast checker. The equality
cases compare independently with the 38 shared base columns, and route
checks are independent of both the letter labels and comparison values. -/
theorem mem_base_of_cached (g : I → CrownF4.Q) (T : I → Nat → Stripe)
    (hT : ∀ l q, isStripedAt (T l (CrownF4.crownKey q).2) (CrownF4.crownKey q).1)
    (S : Nat → Fin 3 → Nat) (C : Nat → Fin 35 → Nat)
    (hC : ∀ q : CrownF4.Q, PackedBinaryRows.combine markedDirection
      (List.ofFn (centerCols C (CrownF4.crownKey q))) = markedDirection)
    (w : List I) (a u : Nat) (ha : a < 8)
    (R : Key → List CachedStage) (hR : ∀ k s, s ∈ R k → CachedStage.Valid s)
    (hRoute : (routesOK (CrownF4.crownKey ∘ g) (fun k => (R k).map CachedStage.stage)
      (CrownF4.crownKey 1) w).2 = true)
    (hright : (w.map g).prod = 1)
    (hc : ∀ j ∈ complementCodes, (evalCached (CrownF4.crownKey ∘ g) T R j w).2 =
      imageStripe (S j) (C j) a u) :
    word rankCocycle checkRank g CrownF4.crownKey (labels T) w ∈ (embedBase (coord S C hC)).range := by
  refine mem_base_of_evalBlock checkRank g T hT (coord S C hC) w
    (unpack rankCocycle checkRank a u) (fun j => (evalBlock (CrownF4.crownKey ∘ g) T j w).2)
    hright (fun q => ?_) (fun _ _ => rfl)
  have hq := crownKey_coverage q
  let k := CrownF4.crownKey q
  have hfast := (evalFast_spec (CrownF4.crownKey ∘ g) T (fun k => (R k).map CachedStage.stage)
    k.2 k.1 hq.1 w hRoute).2.2
  rw [← evalCached_eq _ _ R hR] at hfast
  have he : (evalCached (CrownF4.crownKey ∘ g) T R k.2 w).2 =
      imageStripe (S k.2) (C k.2) a u := hc _ hq.2
  rw [he] at hfast
  rw [← hfast.read_eq]
  exact coord_imageStripe S C hC a u ha q

end Lucchini.G0CachedWarp
