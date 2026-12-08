import Lucchini.Research.G0SharedBlockChecks

namespace Lucchini.G0SharedSigned

open CrownG0Packing G0CachedWarp G0FastWarp G0StripedImage G0StripedWord G0FixedDirection
  G0StripedArithmetic G0PackedLeftWord G0PackedCoordinate WreathLeftCoordinate LabelledCayleyReplay

def stripeInv (s : Stripe) : Stripe :=
  {s with high := s.high ^^^ (stripeMul s s 256).high}

theorem read_stripeInv (s : Stripe) (i : Nat) (hi : i < 256) (hs : isStripedAt s i) :
    read (stripeInv s) i = inversePacket rankCocycle (read s i) := by
  have square := congrArg Prod.snd
    (read_stripeMul s s 256 i hi hs.2.1 hs.2.2 hs.1 hs.2.1)
  apply Prod.ext
  · rfl
  · change field35 (s.high ^^^ (stripeMul s s 256).high) i = _
    rw [field35_xor]
    change field35 (stripeMul s s 256).high i =
      (((read s i).2 ^^^ (read s i).2) ^^^ rankCocycle (read s i).1 (read s i).1) at square
    rw [square, Nat.xor_self, Nat.zero_xor]
    rfl

theorem stripe_inv_valid (s : Stripe) (i : Nat) (hs : isStripedAt s i) :
    isStripedAt (stripeInv s) i := hs

theorem inv_sameLane {s t : Stripe} {i : Nat} (h : sameLane s t i) :
    sameLane (stripeInv s) (stripeInv t) i := by
  exact ⟨h.1,h.2.1,h.2.2.1,by
    change field35 (s.high ^^^ (stripeMul s s 256).high) i =
      field35 (t.high ^^^ (stripeMul t t 256).high) i
    rw [field35_xor,field35_xor,h.2.2.2,(h.mul h).2.2.2]⟩

variable {I : Type*}

def markedLift (g : I → CrownF4.Q) (T : Letter I → Nat → Stripe) (i : I) :
    LabelledWreath CrownF4.Q (Kernel rankCocycle checkRank) :=
  ofLeft (g i) (fun q => readPacket rankCocycle checkRank (labels T (i,false) (CrownF4.crownKey q)))

/-- Verify that the stored negative rows really are inverses of the
positive marked lifts, rather than separate freely chosen labels. -/
theorem signed_lift_spec (g : I → CrownF4.Q) (T : Letter I → Nat → Stripe)
    (hT : ∀ a q, isStripedAt (T a (CrownF4.crownKey q).2) (CrownF4.crownKey q).1)
    (R : Key → List CachedStage) (hR : ∀ k s, s ∈ R k → CachedStage.Valid s)
    (hc : ∀ i, let k := CrownF4.crownKey (g i)⁻¹
      checkRoute k ((R k).map CachedStage.stage) = true)
    (hn : ∀ i j, j ∈ complementCodes → let k := CrownF4.crownKey (g i)⁻¹
      T (i,true) j = stripeInv (warpCached (R k) (T (i,false) (CrownF4.mulKey k (0,j)).2)))
    (l : Letter I) :
    ofLeft (signed g l) (fun q => readPacket rankCocycle checkRank
      (labels T l (CrownF4.crownKey q))) = signed (markedLift g T) l := by
  rcases l with ⟨i,b⟩
  cases b
  · rfl
  · change ofLeft (g i)⁻¹ _ = (markedLift g T i)⁻¹
    unfold markedLift
    rw [crown_signed_inverse _ _ _ _ (fun q => labels_low T (i,false) _)]
    congr 1
    funext q
    congr 1
    let k := CrownF4.crownKey (g i)⁻¹
    let x := CrownF4.crownKey q
    have hq := crownKey_coverage q
    have hstep : CrownF4.mulKey k x = CrownF4.crownKey ((g i)⁻¹*q) :=
      CrownF4.mulKey_spec (g i)⁻¹ q
    have hcol := congrArg Prod.snd (left_key_factors k x.1 x.2)
    let source := T (i,false) (CrownF4.mulKey k (0,x.2)).2
    have hm : isStripedAt source (CrownF4.mulKey k (x.1,x.2)).1 := by
      change isStripedAt source (CrownF4.mulKey k x).1
      rw [hstep]
      change ((CrownF4.mulKey k x).2) = _ at hcol
      dsimp only [source]
      rw [← hcol,hstep]
      exact hT _ _
    have hlane := programStripe_spec k ((R k).map CachedStage.stage) (hc i)
      source x.1 hq.1
    rw [← warpCached_eq (R k) (hR k)] at hlane
    have he := sameLane.read_eq (inv_sameLane hlane)
    change read (T (i,true) x.2) x.1 = inversePacket rankCocycle
      (labels T (i,false) (CrownF4.mulKey k x))
    rw [hn i _ hq.2, he, read_stripeInv _ _ hq.1 (warpStripe_valid _ _ _ _ hq.1 hm),
      read_warpStripe _ _ _ x.2 hq.1]
    change inversePacket rankCocycle (read source (CrownF4.mulKey k x).1) = _
    unfold labels
    rw [show (CrownF4.mulKey k x).2 = (CrownF4.mulKey k (0,x.2)).2 from hcol]

theorem signed_word_spec (g : I → CrownF4.Q) (T : Letter I → Nat → Stripe)
    (h : ∀ l : Letter I, ofLeft (signed g l) (fun q =>
      readPacket rankCocycle checkRank (labels T l (CrownF4.crownKey q))) =
      signed (markedLift g T) l)
    (w : List (Letter I)) :
    word rankCocycle checkRank (signed g) CrownF4.crownKey (labels T) w =
      (w.map (signed (markedLift g T))).prod := by
  unfold word
  simp only [h]

end Lucchini.G0SharedSigned
