import Lucchini.Research.G0CachedWarp

namespace Lucchini.G0SharedBlockChecks

open CrownG0Packing G0CachedWarp G0StripedImage G0StripedWord G0FixedDirection
  G0StripedArithmetic G0PackedLeftWord G0PackedNormalizer PackedBinaryRows

def planeShape (s : Stripe) (m : Fin 3 → Nat) : Prop :=
  s.bit0 = encodePlane (m 0) 256 ∧ s.bit1 = encodePlane (m 1) 256 ∧
    s.bit2 = encodePlane (m 2) 256

theorem planeShape_spec (s : Stripe) (m : Fin 3 → Nat) (hs : planeShape s m)
    (i : Nat) (hi : i < 256) : isStripedAt s i :=
  ⟨hs.1.symm ▸ encodePlane_valid _ _ _ hi,hs.2.1.symm ▸ encodePlane_valid _ _ _ hi,
    hs.2.2.symm ▸ encodePlane_valid _ _ _ hi⟩

theorem stripe_shape_all {I : Type*} (T : I → Nat → Stripe) (M : I → Nat → Fin 3 → Nat)
    (h : ∀ a j, j ∈ complementCodes → planeShape (T a j) (M a j))
    (a : I) (q : CrownF4.Q) :
    isStripedAt (T a (CrownF4.crownKey q).2) (CrownF4.crownKey q).1 := by
  have hq := crownKey_coverage q
  exact planeShape_spec _ _ (h a _ hq.2) _ hq.1

theorem center_direction_all (C : Nat → Fin 35 → Nat)
    (h : ∀ j ∈ complementCodes, combine markedDirection (List.ofFn (C j)) =
      repeat35 markedDirection 256) (q : CrownF4.Q) :
    combine markedDirection (List.ofFn (centerCols C (CrownF4.crownKey q))) = markedDirection := by
  have hq := crownKey_coverage q
  let k := CrownF4.crownKey q
  have hs := congrArg (fun s => field35 s k.1) (h k.2 hq.2)
  rw [field35_combine, field35_repeat _ _ _ (by decide) hq.1, List.map_ofFn] at hs
  exact hs

theorem right_of_cached_identity {I : Type*} (g : I → CrownF4.Q) (T : I → Nat → Stripe)
    (ht : ∀ a q, isStripedAt (T a (CrownF4.crownKey q).2) (CrownF4.crownKey q).1)
    (R : Key → List CachedStage) (hR : ∀ k s, s ∈ R k → CachedStage.Valid s)
    (w : List I)
    (hRoute : (G0FastWarp.routesOK (CrownF4.crownKey ∘ g) (fun k => (R k).map CachedStage.stage)
      (CrownF4.crownKey 1) w).2 = true)
    (he : (evalCached (CrownF4.crownKey ∘ g) T R (CrownF4.crownKey 1).2 w).1 =
      CrownF4.crownKey 1) : (w.map g).prod = 1 := by
  have h := (G0FastWarp.evalFast_spec (CrownF4.crownKey ∘ g) T
    (fun k => (R k).map CachedStage.stage) (CrownF4.crownKey 1).2 0 (by decide) w hRoute).2.1
  rw [← evalCached_eq _ _ R hR, he, (evalBlock_spec g T ht 1 w).1] at h
  exact CrownF4.crownKey_injective h.symm

end Lucchini.G0SharedBlockChecks
