module

public import Lucchini.Research.BinaryCrownLabels
public import Lucchini.Research.CayleyKernelGenerators

@[expose] public section

namespace Lucchini.CrownCore20Interface

open BinaryCrownLabels CrownF4

abbrev Core (row : Fin 173 → Nat) (table : Fin 3 → Nat × Nat → PackedLabel) :=
  labelledExtension marks (crownLabels core20Diag row table)

/-- It remains to verify only the forbidden fourth powers, coordinatewise,
for the concrete rank-20 label table. The positive witness uses two entries. -/
theorem notKourovka_of_core20_coordinates
    (row : Fin 173 → Nat) (table : Fin 3 → Nat × Nat → PackedLabel)
    (htree : table 0 (0,65) = (0,false))
    (hchord : table 0 (65,65) = (1,false))
    (hbad : ∀ y : Core row table,
      (labelledProjection marks (crownLabels core20Diag row table) y)^4 = 1 →
      ¬ good (labelledProjection marks (crownLabels core20Diag row table) y) →
      ∀ v : Q, (y.val ^ 4).left v = 1) :
    ¬ Kourovka.«20.49».kourovka_20_49 := by
  let l := crownLabels core20Diag row table
  let φ := labelledProjection marks l
  have h8 : orderOf (labelledMark marks l 0) = 8 := by
    apply core20_mark_order_eight
    · change fromMasks core20Diag row (table 0 (crownKey 1)).1
        (table 0 (crownKey 1)).2 = 1
      rw [identity_key, htree]
      ext i <;> simp [fromMasks]
    · change fromMasks core20Diag row (table 0 (crownKey markX)).1
        (table 0 (crownKey markX)).2 = fromMasks core20Diag row 1 false
      rw [markX_key, hchord]
  have hg : ∀ y : Core row table, (φ y)^4 = 1 → ¬ good (φ y) → y^4 = 1 := by
    intro y hy hn
    apply Subtype.ext
    apply SemidirectProduct.ext
    · funext v
      exact hbad y hy hn v
    · change φ (y^4) = 1
      rw [map_pow]
      exact hy
  exact notKourovka_of_checked_selective_crown φ good
    (labelledProjection_surjective marks l marks_generate)
    exponent_eq_sixty _ h8 good_pow_two
    (labelledProjection_ker_pow marks l 4 four) hg
    full_of_exponent_fifteen_and_good no_generating_pair

end Lucchini.CrownCore20Interface
