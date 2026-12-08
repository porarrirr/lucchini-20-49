module

public import Lucchini.Research.CrownF4

@[expose] public section

namespace Lucchini.CrownF4

theorem add_sq (x y : F) : (x + y)^2 = x^2 + y^2 :=
  (by decide : ∀ a b : F, (a+b)^2 = a^2+b^2) x y

theorem sq_sq (x : F) : (x^2)^2 = x :=
  (by decide : ∀ a : F, (a^2)^2 = a) x

private theorem mixed_square (a b e f g h : F) (hd : e*h-f*g=1) :
    ((a*e+b*g)*(a*f+b*h))^2 = (a*b)^2+a*(e*f)^2+b*(g*h)^2 := by
  have hh : e*h+g*f=1 := by simpa [sub_eq_add_neg, neg_eq_self, mul_comm g f] using hd
  calc
    ((a*e+b*g)*(a*f+b*h))^2 = (a^2*(e*f)+b^2*(g*h)+a*b*(e*h+g*f))^2 := by
      congr 1
      ring
    _ = (a^2*(e*f)+b^2*(g*h)+a*b)^2 := by rw [hh, mul_one]
    _ = _ := by
      rw [add_sq, add_sq, mul_pow (a^2) (e*f) 2, mul_pow (b^2) (g*h) 2, sq_sq, sq_sq]
      abel

/-- Frobenius untwist of the quotient generator of the symmetric square. -/
def crossed (h : H) : V :=
  let A : Matrix (Fin 2) (Fin 2) F := h
  ![(A 0 0 * A 0 1)^2, (A 1 0 * A 1 1)^2]

theorem crossed_mul (h k : H) :
    crossed (h*k) = crossed h + Matrix.SpecialLinearGroup.toLin' h (crossed k) := by
  let A : Matrix (Fin 2) (Fin 2) F := h
  let B : Matrix (Fin 2) (Fin 2) F := k
  have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact k.property
  funext i
  fin_cases i
  · simpa [crossed, A, B, Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, add_assoc] using
      mixed_square (A 0 0) (A 0 1) (B 0 0) (B 0 1) (B 1 0) (B 1 1) hd
  · simpa [crossed, A, B, Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, add_assoc] using
      mixed_square (A 1 0) (A 1 1) (B 0 0) (B 0 1) (B 1 0) (B 1 1) hd

def diagonal : H :=
  ⟨matrix2 omegaF 0 0 (omegaF+1), by rw [Matrix.det_fin_two]; decide⟩

theorem crossed_diagonal : crossed diagonal = 0 := by
  funext i
  fin_cases i <;> decide

theorem crossed_transvection_first : crossed transvection 0 = 1 := by decide

theorem diagonal_fixed_eq_zero (v : V)
    (hv : Matrix.SpecialLinearGroup.toLin' diagonal v = v) : v = 0 := by
  rw [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply] at hv
  funext i
  fin_cases i
  · have hh : omegaF * v 0 = v 0 := by
      simpa [diagonal, matrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
    exact (by decide : ∀ z : F, omegaF*z=z → z=0) _ hh
  · have hh : (omegaF+1) * v 1 = v 1 := by
      simpa [diagonal, matrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    exact (by decide : ∀ z : F, (omegaF+1)*z=z → z=0) _ hh

theorem crossed_not_coboundary (v : V) :
    ¬ ∀ h : H, crossed h = v - Matrix.SpecialLinearGroup.toLin' h v := by
  intro hv
  have hdiag := hv diagonal
  rw [crossed_diagonal] at hdiag
  have hzero : v = 0 := diagonal_fixed_eq_zero v (sub_eq_zero.mp hdiag.symm).symm
  have htrans : crossed transvection = 0 := by simpa [hzero] using hv transvection
  exact (by decide : (1 : F) ≠ 0)
    (crossed_transvection_first.symm.trans (congrFun htrans 0))

end Lucchini.CrownF4
