module

public import Lucchini.Research.CrownF4Generation

@[expose] public section

namespace Lucchini.CrownF4

abbrev Mat := Matrix (Fin 2) (Fin 2) F

def asMatrix : H → Mat := fun h => h

theorem additive_sl_span : AddSubgroup.closure (Set.range asMatrix) = ⊤ := by
  let A := AddSubgroup.closure (Set.range asMatrix)
  have ofDet (M : Mat) (hM : M.det = 1) : M ∈ A :=
    AddSubgroup.subset_closure ⟨⟨M,hM⟩,rfl⟩
  have hI : matrix2 1 0 0 1 ∈ A := ofDet _ (by rw [Matrix.det_fin_two]; decide)
  have hSwap : matrix2 0 1 1 0 ∈ A := ofDet _ (by rw [Matrix.det_fin_two]; decide)
  have h11 (x : F) : matrix2 x 0 0 0 ∈ A := by
    have h : matrix2 x 1 1 0 ∈ A := ofDet _ (by
      simp [Matrix.det_fin_two, matrix2, neg_eq_self])
    convert A.sub_mem h hSwap using 1
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [matrix2]
  have h12 (x : F) : matrix2 0 x 0 0 ∈ A := by
    have h : matrix2 1 x 0 1 ∈ A := ofDet _ (by simp [Matrix.det_fin_two, matrix2])
    convert A.sub_mem h hI using 1
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [matrix2]
  have h21 (x : F) : matrix2 0 0 x 0 ∈ A := by
    have h : matrix2 1 0 x 1 ∈ A := ofDet _ (by simp [Matrix.det_fin_two, matrix2])
    convert A.sub_mem h hI using 1
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [matrix2]
  have h22 (x : F) : matrix2 0 0 0 x ∈ A := by
    have h : matrix2 0 1 1 x ∈ A := ofDet _ (by
      simp [Matrix.det_fin_two, matrix2, neg_eq_self])
    convert A.sub_mem h hSwap using 1
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [matrix2]
  apply top_unique
  intro M _
  change M ∈ A
  have hsum := A.add_mem (A.add_mem (h11 (M 0 0)) (h12 (M 0 1)))
    (A.add_mem (h21 (M 1 0)) (h22 (M 1 1)))
  convert hsum using 1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [matrix2]

def columns (M : Mat) : V × V := (fun i => M i 0, fun i => M i 1)

def columnsMatrix (v : V × V) : Mat :=
  matrix2 (v.1 0) (v.2 0) (v.1 1) (v.2 1)

theorem columns_columnsMatrix (v : V × V) : columns (columnsMatrix v) = v := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

def actOnColumns (h : H) (v : V × V) : V × V :=
  (rho h v.1, rho h v.2)

def orbitColumnHom (B : Mat) : Mat →+ V × V where
  toFun X := columns (X*B)
  map_zero' := by rw [zero_mul]; rfl
  map_add' X Y := by rw [add_mul]; rfl

theorem orbitColumnHom_surjective (B : Mat) (hB : B.det ≠ 0) :
    Function.Surjective (orbitColumnHom B) := by
  intro w
  let C : Mat := B.det⁻¹ • B.adjugate
  have hC : C*B=1 := by
    rw [show C = B.det⁻¹ • B.adjugate from rfl, smul_mul_assoc,
      Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hB, one_smul]
  use columnsMatrix w * C
  change columns ((columnsMatrix w * C)*B) = w
  rw [mul_assoc, hC, mul_one, columns_columnsMatrix]

theorem orbitColumnHom_action (v : V × V) (h : H) :
    orbitColumnHom (columnsMatrix v) (asMatrix h) = actOnColumns h v := by
  apply Prod.ext <;> funext i <;>
    simp [columns, columnsMatrix, orbitColumnHom, asMatrix, actOnColumns,
      Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply,
      Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
  all_goals fin_cases i <;> rfl

theorem good_columns_span (v : V × V) (hv : (columnsMatrix v).det ≠ 0) :
    AddSubgroup.closure (Set.range fun h : H => actOnColumns h v) = ⊤ := by
  let f := orbitColumnHom (columnsMatrix v)
  have hh := congrArg (AddSubgroup.map f) additive_sl_span
  rw [AddMonoidHom.map_closure, AddSubgroup.map_top_of_surjective _ (orbitColumnHom_surjective _ hv)] at hh
  have hi : f '' Set.range asMatrix = Set.range (fun h : H => actOnColumns h v) := by
    ext x
    constructor
    · rintro ⟨_, ⟨h,rfl⟩, rfl⟩
      exact ⟨h, (orbitColumnHom_action v h).symm⟩
    · rintro ⟨h, rfl⟩
      exact ⟨asMatrix h, ⟨h,rfl⟩, orbitColumnHom_action v h⟩
  rwa [hi] at hh

abbrev projection : Q →* H := SemidirectProduct.rightHom

theorem conj_translation (x : Q) (w : W) :
    x * SemidirectProduct.inl w * x⁻¹ =
      SemidirectProduct.inl (action x.right w) := by
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.right_inl,
      SemidirectProduct.left_inl, SemidirectProduct.inv_left, SemidirectProduct.mul_right,
      mul_one, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    simpa only [mul_assoc] using mul_inv_cancel_comm_assoc x.left (action x.right w)
  · simp

/-- A subgroup surjecting to the complement and containing a full-rank
translation contains the entire crown. -/
theorem full_of_projection_and_good (L : Subgroup Q)
    (hproj : L.map projection = ⊤) (q : Q) (hq : q ∈ L) (hg : good q) :
    L = ⊤ := by
  let A : AddSubgroup (V × V) :=
    (L.comap (SemidirectProduct.inl (φ := action))).toAddSubgroup
  have he : q = SemidirectProduct.inl q.left := SemidirectProduct.ext rfl hg.1
  have hd : (columnsMatrix q.left.toAdd).det ≠ 0 := by
    simpa [columnsMatrix, matrix2, Matrix.det_fin_two, mul_comm] using hg.2
  have hL : AddSubgroup.closure (Set.range fun h : H =>
      actOnColumns h q.left.toAdd) ≤ A := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨h, rfl⟩
    have hh : h ∈ L.map projection := by rw [hproj]; exact Subgroup.mem_top h
    obtain ⟨a, ha, haq⟩ := hh
    change a.right = h at haq
    have hw := L.mul_mem (L.mul_mem ha hq) (L.inv_mem ha)
    rw [he, conj_translation, haq] at hw
    exact hw
  rw [good_columns_span _ hd] at hL
  have hall (w : W) : SemidirectProduct.inl (φ := action) w ∈ L :=
    hL (AddSubgroup.mem_top w.toAdd)
  apply top_unique
  intro x _
  have hx : x.right ∈ L.map projection := by rw [hproj]; exact Subgroup.mem_top x.right
  obtain ⟨a, ha, hr⟩ := hx
  change a.right = x.right at hr
  have hright : (x*a⁻¹).right = 1 := by simp [hr]
  have hi : x*a⁻¹ = SemidirectProduct.inl (φ := action) ((x*a⁻¹).left) :=
    SemidirectProduct.ext rfl hright
  have hm : x*a⁻¹ ∈ L := by rw [hi]; exact hall _
  simpa [mul_assoc] using L.mul_mem hm ha

end Lucchini.CrownF4
