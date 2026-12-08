import Lucchini.Research.G0StripedWord

namespace Lucchini.G0FastWarp

open G0StripedArithmetic G0StripedWord G0FixedDirection G0PackedLeftWord

theorem field35_shr (v i d : Nat) :
    field35 (v >>> (35*d)) i = field35 v (i+d) := by
  rw [field35, ← Nat.shiftRight_add, ← Nat.mul_add, Nat.add_comm d i]
  rfl

theorem field35_shl (v i d : Nat) (h : d ≤ i) :
    field35 (v <<< (35*d)) i = field35 v (i-d) := by
  have e : 35*i = 35*d + 35*(i-d) := by omega
  unfold field35
  rw [e, Nat.shiftRight_add, Nat.shiftLeft_shiftRight]

theorem and_top (v i : Nat) : field35 v i &&& topSlot = field35 v i := by
  unfold topSlot
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod _ _

/-- An output lane either uses source i + d, source i - d,
or the unchanged source i. The three masks are mutually exclusive
by construction, with the down case also checking d ≤ i. -/
structure Stage where
  distance : Nat
  up : Nat
  down : Nat
  deriving DecidableEq

def laneFrom (s : Stage) (i : Nat) : Nat :=
  if s.up.testBit i then i+s.distance
  else if s.down.testBit i && decide (s.distance ≤ i) then i-s.distance else i

def selectMask (s : Stage) (k : Nat) : Nat :=
  pack35 256 (fun i =>
    let a := s.up.testBit i
    let b := !a && s.down.testBit i && decide (s.distance ≤ i)
    if (if k = 0 then a else if k = 1 then b else !a && !b) then topSlot else 0)

def runStage (s : Stage) (x : Nat) : Nat :=
  (selectMask s 0 &&& (x >>> (35*s.distance))) |||
  (selectMask s 1 &&& (x <<< (35*s.distance))) |||
  (selectMask s 2 &&& x)

theorem field35_or (v w i : Nat) :
    field35 (v ||| w) i = field35 v i ||| field35 w i := by
  unfold field35
  rw [Nat.shiftRight_or_distrib, Nat.or_mod_two_pow]

theorem maskField (s : Stage) (k i : Nat) (hi : i < 256) :
    field35 (selectMask s k) i =
      let a := s.up.testBit i
      let b := !a && s.down.testBit i && decide (s.distance ≤ i)
      if (if k = 0 then a else if k = 1 then b else !a && !b) then topSlot else 0 := by
  unfold selectMask
  rw [field35_pack35 _ _ _ hi]
  apply Nat.mod_eq_of_lt
  dsimp only
  split_ifs <;> decide

theorem runStage_spec (s : Stage) (x i : Nat) (hi : i < 256) :
    field35 (runStage s x) i = field35 x (laneFrom s i) := by
  simp only [runStage, field35_or, field35_and, maskField _ _ _ hi, field35_shr,
    laneFrom]
  by_cases hd : s.distance ≤ i
  · rw [field35_shl x i s.distance hd]
    cases s.up.testBit i <;> cases s.down.testBit i <;>
      simp [hd,show ∀ v j, topSlot &&& field35 v j = field35 v j from
        fun v j => (Nat.and_comm _ _).trans (and_top v j)]
  · cases s.up.testBit i <;> cases s.down.testBit i <;>
      simp [hd,show ∀ v j, topSlot &&& field35 v j = field35 v j from
        fun v j => (Nat.and_comm _ _).trans (and_top v j)]

def laneProgram : List Stage → Nat → Nat
  | [], i => i
  | s::ss, i => laneProgram ss (laneFrom s i)

def runProgram : List Stage → Nat → Nat
  | [], x => x
  | s::ss, x => runStage s (runProgram ss x)

def safeProgram : List Stage → Bool
  | [] => true
  | s::ss =>
      (List.range 256).all (fun i => decide (laneFrom s i < 256)) && safeProgram ss

theorem runProgram_spec (p : List Stage) (x i : Nat) (hi : i < 256) (hp : safeProgram p = true) :
    field35 (runProgram p x) i = field35 x (laneProgram p i) := by
  induction p generalizing i with
  | nil => rfl
  | cons s ss ih =>
    simp only [safeProgram, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hp
    rw [runProgram, runStage_spec s _ i hi, laneProgram, ih _ (hp.1 i hi) hp.2]

def checkRoute (g : Key) (p : List Stage) : Bool :=
  safeProgram p && (List.range 256).all
    (fun i => laneProgram p i == (CrownF4.mulKey g (i,0)).1)

theorem runProgram_warp (g : Key) (p : List Stage) (hp : checkRoute g p = true)
    (x i u : Nat) (hi : i < 256) :
    field35 (runProgram p x) i = field35 (warp35 g x) i := by
  simp only [checkRoute, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hp
  rw [runProgram_spec p x i hi hp.1, hp.2 i hi, warp35_spec g x u i hi,
    left_key_factors g i u]

def programStripe (p : List Stage) (s : Stripe) : Stripe :=
  ⟨runProgram p s.bit0, runProgram p s.bit1, runProgram p s.bit2, runProgram p s.high⟩

def sameLane (x y : Stripe) (i : Nat) : Prop :=
  field35 x.bit0 i = field35 y.bit0 i ∧ field35 x.bit1 i = field35 y.bit1 i ∧
    field35 x.bit2 i = field35 y.bit2 i ∧ field35 x.high i = field35 y.high i

theorem sameLane.trans {x y z : Stripe} {i : Nat}
    (h : sameLane x y i) (k : sameLane y z i) : sameLane x z i :=
  ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.1.trans k.2.2.1,h.2.2.2.trans k.2.2.2⟩

theorem sameLane.read_eq {x y : Stripe} {i : Nat} (h : sameLane x y i) :
    G0StripedArithmetic.read x i = G0StripedArithmetic.read y i := by
  simp only [G0StripedArithmetic.read, laneBit, h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem sameLane.mul {x y z t : Stripe} {i n : Nat}
    (h : sameLane x y i) (k : sameLane z t i) :
    sameLane (stripeMul x z n) (stripeMul y t n) i := by
  simp only [sameLane,stripeMul,field35_xor,field35_and,h.1,h.2.1,h.2.2.1,h.2.2.2,
    k.1,k.2.1,k.2.2.1,k.2.2.2, and_self]

theorem programStripe_spec (g : Key) (p : List Stage) (hp : checkRoute g p = true)
    (s : Stripe) (i : Nat) (hi : i < 256) :
    sameLane (programStripe p s) (warpStripe g s) i :=
  ⟨runProgram_warp g p hp _ i 0 hi,runProgram_warp g p hp _ i 0 hi,
    runProgram_warp g p hp _ i 0 hi,runProgram_warp g p hp _ i 0 hi⟩

variable {I : Type*}

def evalFast (g : I → Key) (T : I → Nat → Stripe) (R : Key → List Stage) (u : Nat) :
    List I → Key × Stripe
  | [] => (CrownF4.crownKey 1, zeroStripe)
  | a :: w =>
    let r := evalFast g T R u w
    let t := T a (CrownF4.mulKey r.1 (0,u)).2
    (CrownF4.mulKey (g a) r.1, stripeMul (programStripe (R r.1) t) r.2 256)

/-- The input key is independent of a route implementation and the
stripe table; only the suffix word determines what must be checked. -/
def routesOK (g : I → Key) (R : Key → List Stage) : Key → List I → Key × Bool
  | k, [] => (k,true)
  | k, a::w =>
    let r := routesOK g R k w
    (CrownF4.mulKey (g a) r.1, checkRoute r.1 (R r.1) && r.2)

theorem evalFast_spec (g : I → Key) (T : I → Nat → Stripe) (R : Key → List Stage)
    (u i : Nat) (hi : i < 256) (w : List I)
    (hR : (routesOK g R (CrownF4.crownKey 1) w).2 = true) :
    let r := evalFast g T R u w
    let t := evalBlock g T u w
    r.1 = (routesOK g R (CrownF4.crownKey 1) w).1 ∧
      r.1 = t.1 ∧ sameLane r.2 t.2 i := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons a w ih =>
    simp only [routesOK, Bool.and_eq_true] at hR
    obtain ⟨hkey,hprod,htail⟩ := ih hR.2
    let r := evalFast g T R u w
    let t := evalBlock g T u w
    change r.1 = _ at hkey
    change r.1 = t.1 at hprod
    change sameLane r.2 t.2 i at htail
    have hroutes : checkRoute r.1 (R r.1) = true := hkey ▸ hR.1
    simp only [evalFast, evalBlock, routesOK]
    refine ⟨congrArg (CrownF4.mulKey (g a)) hkey,
      congrArg (CrownF4.mulKey (g a)) hprod, ?_⟩
    exact (programStripe_spec r.1 (R r.1) hroutes
      (T a (CrownF4.mulKey r.1 (0,u)).2) i hi |>.trans
      (by rw [hprod]; exact ⟨rfl,rfl,rfl,rfl⟩)).mul htail

end Lucchini.G0FastWarp
