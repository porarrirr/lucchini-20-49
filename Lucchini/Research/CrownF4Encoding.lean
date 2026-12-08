module

public import Lucchini.Research.CrownF4SmallIndex

@[expose] public section

namespace Lucchini.CrownF4

theorem columnsMatrix_columns (A : Mat) : columnsMatrix (columns A) = A := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem columnsMatrix_add (v w : V × V) :
    columnsMatrix (v+w) = columnsMatrix v + columnsMatrix w := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem columnsMatrix_action (h : H) (v : V × V) :
    columnsMatrix (actOnColumns h v) = (h : Mat) * columnsMatrix v := by
  have hh := congrArg columnsMatrix (orbitColumnHom_action v h)
  change columnsMatrix (columns ((h : Mat) * columnsMatrix v)) =
    columnsMatrix (actOnColumns h v) at hh
  rw [columnsMatrix_columns] at hh
  exact hh.symm

/-- The certificate's right Cayley step: left translation plus the second
translation acted on by the first complement matrix. -/
theorem crown_translation_mul (x y : Q) :
    columnsMatrix ((x*y).left.toAdd) =
      columnsMatrix x.left.toAdd + (x.right : Mat) * columnsMatrix y.left.toAdd := by
  have h : (x*y).left.toAdd = x.left.toAdd + actOnColumns x.right y.left.toAdd := rfl
  rw [h, columnsMatrix_add, columnsMatrix_action]

def pack4 (a b c d : F) : Nat :=
  (encode a).val + 4*(encode b).val + 16*(encode c).val + 64*(encode d).val

private theorem pack4_eq_bits {a b c d u v w z : F}
    (h : pack4 a b c d = pack4 u v w z) :
    a = u ∧ b = v ∧ c = w ∧ d = z := by
  have ha := (encode a).isLt
  have hb := (encode b).isLt
  have hc := (encode c).isLt
  have hd := (encode d).isLt
  have hu := (encode u).isLt
  have hv := (encode v).isLt
  have hw := (encode w).isLt
  have hz := (encode z).isLt
  unfold pack4 at h
  have inj : Function.Injective encode := encoding.injective
  have h0 := congrArg (fun n : Nat => n % 4) h
  have h1 := congrArg (fun n : Nat => n / 4 % 4) h
  have h2 := congrArg (fun n : Nat => n / 16 % 4) h
  have h3 := congrArg (fun n : Nat => n / 64) h
  refine ⟨inj (Fin.ext (by omega)), inj (Fin.ext (by omega)),
    inj (Fin.ext (by omega)), inj (Fin.ext (by omega))⟩

/-- Column-major for translations, row-major for the complement. Keeping
the sparse matrix key avoids depending on the order of enumeration. -/
def crownKey (q : Q) : Nat × Nat :=
  let w := q.left.toAdd
  let h : Mat := q.right
  (pack4 (w.1 0) (w.1 1) (w.2 0) (w.2 1),
   pack4 (h 0 0) (h 0 1) (h 1 0) (h 1 1))

theorem crownKey_injective : Function.Injective crownKey := by
  intro x y he
  obtain ⟨h00,h01,h10,h11⟩ := pack4_eq_bits (congrArg Prod.fst he)
  obtain ⟨k00,k01,k10,k11⟩ := pack4_eq_bits (congrArg Prod.snd he)
  apply SemidirectProduct.ext
  · change x.left.toAdd = y.left.toAdd
    apply Prod.ext <;> funext i <;> fin_cases i
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  · apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact k00
    · exact k01
    · exact k10
    · exact k11

theorem markX_key : crownKey markX = (65,65) := by decide
theorem lift3_key : crownKey lift3 = (0,84) := by decide
theorem lift5_key : crownKey lift5 = (0,148) := by decide

def marks : Fin 3 → Q := ![markX, lift3, lift5]

theorem marks_generate : Subgroup.closure (Set.range marks) = ⊤ := by
  have hset : Set.range marks = ({markX,lift3,lift5} : Set Q) := by
    ext q
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [marks]
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  rw [hset, certificate_marks_generate]

end Lucchini.CrownF4
