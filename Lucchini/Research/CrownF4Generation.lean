module

public import Lucchini.Research.CrownF4Cocycle

@[expose] public section

namespace Lucchini.CrownF4

abbrev rho (h : H) : V ≃ₗ[F] V := Matrix.SpecialLinearGroup.toLin' h

theorem crossed_one : crossed 1 = 0 := by
  funext i
  fin_cases i <;> decide

private theorem vanish_if_pair_generates {P : Type*} [Group P]
    (ρ : P → V ≃ₗ[F] V) (c : P → V)
    (h₁ : c 1 = 0) (hm : ∀ a b, c (a*b) = c a + ρ a (c b))
    (a b : P) (ha : c a = 0) (hb : c b = 0)
    (hgen : Subgroup.closure ({a,b} : Set P) = ⊤) : ∀ p, c p = 0 := by
  let Z : Subgroup P :=
    { carrier := {p | c p = 0}
      one_mem' := h₁
      mul_mem' := fun hx hy => by
        change c _ = 0
        rw [hm, hx, hy, map_zero, add_zero]
      inv_mem' := fun {x} hx => by
        change c x⁻¹ = 0
        have hi := hm x⁻¹ x
        rwa [inv_mul_cancel, h₁, hx, map_zero, add_zero, eq_comm] at hi }
  have hle : Subgroup.closure ({a,b} : Set P) ≤ Z := by
    rw [Subgroup.closure_le]
    rintro p (rfl | rfl)
    · exact ha
    · exact hb
  rw [hgen] at hle
  intro p
  exact hle (Subgroup.mem_top p)

def combine (r s : F) (x : V × V) : V := r • x.1 + s • x.2

def shift (v : V) (s : F) (h : H) : V := v - rho h v + s • crossed h

theorem shift_one (v : V) (s : F) : shift v s 1 = 0 := by
  simp [shift, crossed_one]

theorem shift_mul (v : V) (s : F) (a b : H) :
    shift v s (a*b) = shift v s a + rho a (shift v s b) := by
  have hh : rho (a*b) v = rho a (rho b v) := by
    change Matrix.SpecialLinearGroup.toLin' (a*b) v = _
    rw [map_mul]
    rfl
  simp only [shift, hh, crossed_mul, smul_add, map_add, map_sub, map_smul]
  abel

abbrev Params := F × F × V × F

def phase (p : Params) (q : Q) : V :=
  combine p.1 p.2.1 q.left.toAdd + shift p.2.2.1 p.2.2.2 q.right

theorem phase_one (p : Params) : phase p 1 = 0 := by
  simp [phase, combine, shift_one]

theorem phase_mul (p : Params) (a b : Q) :
    phase p (a*b) = phase p a + rho a.right (phase p b) := by
  have hl : (a*b).left.toAdd =
      (a.left.toAdd.1 + rho a.right b.left.toAdd.1,
       a.left.toAdd.2 + rho a.right b.left.toAdd.2) := rfl
  simp only [phase, SemidirectProduct.mul_right, hl, combine, shift_mul, smul_add,
    map_add, map_smul]
  abel

def phaseHom (q : Q) : Params →+ V where
  toFun p := phase p q
  map_zero' := by simp [phase, combine, shift]
  map_add' p p' := by
    simp only [phase, combine, shift, Prod.fst_add, Prod.snd_add,
      add_smul, map_add]
    abel

def evaluation (a b : Q) : Params →+ V × V :=
  (phaseHom a).prod (phaseHom b)

private theorem exists_nonzero_phase_kernel (a b : Q) :
    ∃ p : Params, p ≠ 0 ∧ evaluation a b p = 0 := by
  classical
  by_contra h
  have hj : Function.Injective (evaluation a b) := by
    intro x y he
    have hxy : evaluation a b (x-y) = 0 := by rw [map_sub, he, sub_self]
    by_contra hne
    exact h ⟨x-y, sub_ne_zero.mpr hne, hxy⟩
  have hcard := Fintype.card_le_of_injective (evaluation a b) hj
  have hv : Fintype.card V = 16 := by simp [card_f4]
  have hp : Fintype.card Params = 1024 := by simp [Params, card_f4, hv]
  rw [hp, Fintype.card_prod, hv] at hcard
  omega

private theorem shift_everywhere_zero (v : V) (s : F)
    (h : ∀ k, shift v s k = 0) : v = 0 ∧ s = 0 := by
  have hdiag : v - rho diagonal v = 0 := by simpa [shift, crossed_diagonal] using h diagonal
  have hv : v = 0 := diagonal_fixed_eq_zero v (sub_eq_zero.mp hdiag).symm
  have hs : s = 0 := by
    simpa [shift, hv, crossed_transvection_first] using congrFun (h transvection) 0
  exact ⟨hv, hs⟩

/-- The certificate's concrete order-15360 crown has no generating pair. -/
theorem no_generating_pair (a b : Q) : Subgroup.closure ({a,b} : Set Q) ≠ ⊤ := by
  intro hgen
  obtain ⟨p, hp, he⟩ := exists_nonzero_phase_kernel a b
  have ha : phase p a = 0 := congrArg Prod.fst he
  have hb : phase p b = 0 := congrArg Prod.snd he
  have hz := vanish_if_pair_generates (fun q : Q => rho q.right) (phase p)
    (phase_one p) (phase_mul p) a b ha hb hgen
  let e : V := ![1,0]
  let qa : Q := SemidirectProduct.inl (Multiplicative.ofAdd (e,0))
  let qb : Q := SemidirectProduct.inl (Multiplicative.ofAdd (0,e))
  have hfirst : p.1 = 0 := by
    simpa [qa, e, phase, combine, shift_one] using congrFun (hz qa) 0
  have hsecond : p.2.1 = 0 := by
    simpa [qb, e, phase, combine, shift_one] using congrFun (hz qb) 0
  have ha' : shift p.2.2.1 p.2.2.2 a.right = 0 := by simpa [phase, combine, hfirst, hsecond] using ha
  have hb' : shift p.2.2.1 p.2.2.2 b.right = 0 := by simpa [phase, combine, hfirst, hsecond] using hb
  let π : Q →* H := SemidirectProduct.rightHom
  have hproj : Subgroup.closure ({a.right,b.right} : Set H) = ⊤ := by
    have hm := congrArg (Subgroup.map π) hgen
    rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective π
      SemidirectProduct.rightHom_surjective] at hm
    simpa [π] using hm
  obtain ⟨hv, hs⟩ := shift_everywhere_zero p.2.2.1 p.2.2.2
    (vanish_if_pair_generates rho (shift p.2.2.1 p.2.2.2) (shift_one ..)
      (shift_mul p.2.2.1 p.2.2.2) a.right b.right ha' hb' hproj)
  exact hp (Prod.ext hfirst (Prod.ext hsecond (Prod.ext hv hs)))

end Lucchini.CrownF4
