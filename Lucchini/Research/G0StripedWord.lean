import Lucchini.Research.G0StripedArithmetic

namespace Lucchini.G0StripedWord

open G0StripedArithmetic G0PackedCoordinate G0PackedLeftWord CrownG0Packing
  G0FixedDirection WreathLeftCoordinate

abbrev Key := Nat × Nat

def zeroStripe : Stripe := ⟨0,0,0,0⟩

theorem read_zero (i : Nat) : read zeroStripe i = (0,0) := by
  simp [G0StripedArithmetic.read, zeroStripe, packParity, laneBit, field35]

theorem zero_valid (i : Nat) : isStripedAt zeroStripe i := by
  simp [isStripedAt, isPlaneAt, zeroStripe, laneBit, field35]

def warpStripe (g : Key) (s : Stripe) : Stripe :=
  ⟨warp35 g s.bit0, warp35 g s.bit1, warp35 g s.bit2, warp35 g s.high⟩

theorem read_warpStripe (g : Key) (s : Stripe) (i u : Nat) (hi : i < 256) :
    read (warpStripe g s) i = read s (CrownF4.mulKey g (i,u)).1 := by
  simp only [G0StripedArithmetic.read, laneBit, warpStripe, warp35_spec g _ u i hi]

theorem warpStripe_valid (g : Key) (s : Stripe) (i u : Nat) (hi : i < 256)
    (hs : isStripedAt s (CrownF4.mulKey g (i,u)).1) :
    isStripedAt (warpStripe g s) i := by
  have move (x : Nat) (h : isPlaneAt x (CrownF4.mulKey g (i,u)).1) :
      isPlaneAt (warp35 g x) i := by
    let P := fun v : Nat => v = if v.testBit 0 then topSlot else 0
    change P (field35 (warp35 g x) i)
    change P (field35 x (CrownF4.mulKey g (i,u)).1) at h
    exact (warp35_spec g x u i hi).symm ▸ h
  exact ⟨move _ hs.1,move _ hs.2.1,move _ hs.2.2⟩

variable {I : Type*}

/-- Evaluate one complement block. The first field is the word's crown
key, independent of the choice of the input vertex. All letter labels
are drawn from the same shared signed table. -/
def evalBlock (g : I → Key) (T : I → Nat → Stripe) (u : Nat) :
    List I → Key × Stripe
  | [] => (CrownF4.crownKey 1, zeroStripe)
  | a :: w =>
    let r := evalBlock g T u w
    let t := T a (CrownF4.mulKey r.1 (0,u)).2
    (CrownF4.mulKey (g a) r.1, stripeMul (warpStripe r.1 t) r.2 256)

def labels (T : I → Nat → Stripe) (a : I) (k : Key) : Packet := read (T a k.2) k.1

theorem parity_lt (a b c : Bool) : packParity a b c < 8 := by
  cases a <;> cases b <;> cases c <;> decide

theorem labels_low (T : I → Nat → Stripe) (a : I) (k : Key) :
    (labels T a k).1 < 8 := parity_lt _ _ _

private theorem walk_key (g : I → CrownF4.Q) (T : I → Nat → Stripe)
    (q : CrownF4.Q) (w : List I) :
    (walk rankCocycle (fun a => CrownF4.mulKey (CrownF4.crownKey (g a)))
      (labels T) (CrownF4.crownKey q) w).1 = CrownF4.crownKey ((w.map g).prod*q) := by
  induction w with
  | nil => simp [walk]
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    change CrownF4.mulKey (CrownF4.crownKey (g a)) _ = _
    exact (congrArg (CrownF4.mulKey (CrownF4.crownKey (g a))) ih).trans
      (CrownF4.mulKey_spec (g a) ((w.map g).prod*q))

theorem evalBlock_spec (g : I → CrownF4.Q) (T : I → Nat → Stripe)
    (hT : ∀ a p, isStripedAt (T a (CrownF4.crownKey p).2) (CrownF4.crownKey p).1)
    (q : CrownF4.Q) (w : List I) :
    let k := CrownF4.crownKey q
    let r := evalBlock (CrownF4.crownKey ∘ g) T k.2 w
    let p := (w.map g).prod
    r.1 = CrownF4.crownKey p ∧ isStripedAt r.2 k.1 ∧
      read r.2 k.1 =
        (walk rankCocycle (fun a => CrownF4.mulKey (CrownF4.crownKey (g a)))
          (labels T) k w).2 := by
  intro k r p
  have hk : k.1 < 256 := (crownKey_coverage q).1
  induction w with
  | nil => exact ⟨rfl,zero_valid _,read_zero _⟩
  | cons a w ih =>
    dsimp only [p, r, evalBlock, List.map_cons, List.prod_cons]
    let s := evalBlock (CrownF4.crownKey ∘ g) T k.2 w
    let v := (w.map g).prod
    let t := T a (CrownF4.mulKey s.1 (0,k.2)).2
    let walkStep := fun i => CrownF4.mulKey (CrownF4.crownKey (g i))
    let tailWalk := walk rankCocycle walkStep (labels T) k w
    have hv : s.1 = CrownF4.crownKey v := ih.1
    have hm : CrownF4.mulKey s.1 k = CrownF4.crownKey (v*q) := by
      rw [hv]
      exact CrownF4.mulKey_spec v q
    have hshift : (CrownF4.mulKey s.1 (0,k.2)).2 =
        (CrownF4.crownKey (v*q)).2 := by
      rw [← hm]
      exact (congrArg Prod.snd (left_key_factors s.1 k.1 k.2)).symm
    have htail : tailWalk.1 = CrownF4.crownKey (v*q) := walk_key g T q w
    have ht : isStripedAt t (CrownF4.mulKey s.1 (k.1,k.2)).1 := by
      change isStripedAt t (CrownF4.mulKey s.1 k).1
      rw [hm]
      simpa only [t, hshift] using hT a (v*q)
    have ht' := warpStripe_valid s.1 t k.1 k.2 hk ht
    refine ⟨?_, stripeMul_valid _ _ _ _ ht' ih.2.1, ?_⟩
    · rw [hv]
      exact CrownF4.mulKey_spec (g a) v
    · change read (stripeMul (warpStripe s.1 t) s.2 256) k.1 =
        pmul rankCocycle (labels T a tailWalk.1) tailWalk.2
      rw [read_stripeMul _ _ _ _ hk ht'.2.1 ht'.2.2 ih.2.1.1 ih.2.1.2.1,
        read_warpStripe _ _ _ k.2 hk, ih.2.2, htail]
      change pmul rankCocycle (read t (CrownF4.mulKey s.1 k).1) _ = _
      rw [hm]
      simp only [t,hshift,labels,tailWalk,walkStep]

/-- All block equalities for a fixed word imply membership in the
embedded base, provided the right product is one and the comparison
rows are the images of one specified kernel element. -/
theorem mem_base_of_evalBlock (h : checkTable rankCocycle = true)
    (g : I → CrownF4.Q) (T : I → Nat → Stripe)
    (hT : ∀ a p, isStripedAt (T a (CrownF4.crownKey p).2) (CrownF4.crownKey p).1)
    (F : CrownF4.Q → Kernel rankCocycle h →* Kernel rankCocycle h)
    (w : List I) (x : Kernel rankCocycle h) (expected : Nat → Stripe)
    (hright : (w.map g).prod = 1)
    (himage : ∀ q, readPacket rankCocycle h (read (expected (CrownF4.crownKey q).2)
      (CrownF4.crownKey q).1) = F q x)
    (hobs : ∀ u ∈ complementCodes, (evalBlock (CrownF4.crownKey ∘ g) T u w).2 = expected u) :
    word rankCocycle h g CrownF4.crownKey (labels T) w ∈ (embedBase F).range := by
  let W := word rankCocycle h g CrownF4.crownKey (labels T) w
  have hW : W.right = (w.map g).prod := by
    change ((SemidirectProduct.rightHom : LabelledWreath CrownF4.Q (Kernel rankCocycle h)
      →* CrownF4.Q) ((w.map fun a => ofLeft (g a) (fun q =>
        readPacket rankCocycle h (labels T a (CrownF4.crownKey q)))).prod)) = _
    rw [map_list_prod, List.map_map]
    rfl
  refine ⟨x, ?_⟩
  change ofLeft 1 (fun q => F q x) = W
  conv_rhs => rw [← ofLeft_toLeft W, hW, hright]
  congr 1
  funext q
  have he := (evalBlock_spec g T hT q w).2.2
  rw [hobs _ (crownKey_coverage q).2] at he
  rw [← himage q, he]
  exact (crown_walk_spec rankCocycle h g (labels T) (fun a q => labels_low T a _) q w).2.2

end Lucchini.G0StripedWord
