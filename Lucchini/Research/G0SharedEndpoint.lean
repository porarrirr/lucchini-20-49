import Lucchini.Research.G0CandidateKernel
import Lucchini.Research.CayleyKernelGenerators

namespace Lucchini.G0SharedEndpoint

open LabelledCayleyReplay G0CandidateKernel G0SharedSigned G0StripedWord G0StripedImage
  G0StripedArithmetic CrownG0Packing G0FixedDirection G0PackedCoordinate WreathLeftCoordinate
  G0ShortWordBridge

abbrev K := Kernel rankCocycle checkRank
abbrev L (T : Letter (Fin 3) → Nat → Stripe) := markedLift CrownF4.marks T

theorem marked_order_eight (T : Letter (Fin 3) → Nat → Stripe)
    (hzero : labels T (0,false) (0,65) = (0,0))
    (hchord : (labels T (0,false) (65,65)).1 = 2) :
    orderOf (L T 0) = 8 := by
  unfold L markedLift
  change orderOf (ofLeft CrownF4.markX (fun q => readPacket rankCocycle checkRank
    (labels T (0,false) (CrownF4.crownKey q)))) = 8
  apply order_eight_of_two_left_labels
  · exact CrownF4.good_pow_two CrownF4.markX CrownF4.markX_good
  · rw [CrownF4.identity_key, hzero]
    exact unpack_zero _ _
  · rw [CrownF4.markX_key]
    change (unpack rankCocycle checkRank (labels T (0,false) (65,65)).1
      (labels T (0,false) (65,65)).2)^2 ≠ 1
    rw [hchord]
    exact unpack_sq_ne_one _ _ _ _ (by decide) 22 (by decide)
  · exact kernel_four _ _

theorem marked_right (T : Letter (Fin 3) → Nat → Stripe) (i : Fin 3) :
    (L T i).right = CrownF4.marks i := rfl

/-- The only additional premise after a checked normalization and short
presentation is the forbidden fourth-power rule for the candidate. -/
theorem notKourovka_of_shared_candidate
    (F : CrownF4.Q → K →* K) (T : Letter (Fin 3) → Nat → Stripe)
    (hzero : labels T (0,false) (0,65) = (0,0))
    (hchord : (labels T (0,false) (65,65)).1 = 2)
    (hN : ∀ i, L T i ∈ Subgroup.normalizer ((embedBase F).range : Set _))
    (wa wb : Fin 8 → List (Fin 8)) (hW : CheckedWords (embedBase F).range (L T) wa wb)
    (hbad : ∀ y : Ext F (L T), (project F (L T) y)^4 = 1 →
      ¬ CrownF4.good (project F (L T) y) → y^4 = 1) :
    ¬ Kourovka.«20.49».kourovka_20_49 := by
  let y := liftIn F (L T) 0
  have hy : orderOf y = 8 := by
    have h := orderOf_injective (Ext F (L T)).subtype Subtype.val_injective y
    rw [← h]
    exact marked_order_eight T hzero hchord
  exact notKourovka_of_checked_selective_crown (project F (L T)) CrownF4.good
    (project_surjective F (L T) (marked_right T)) CrownF4.exponent_eq_sixty y hy
    CrownF4.good_pow_two
    (kernel_pow_four F (L T) (marked_right T) hN wa wb hW (kernel_four _ _))
    hbad CrownF4.full_of_exponent_fifteen_and_good CrownF4.no_generating_pair

end Lucchini.G0SharedEndpoint
