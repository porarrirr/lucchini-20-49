module

public import Lucchini.Research.G0ActualBase
public import Lucchini.Research.G0ActualActions
public import Lucchini.Research.G0CertificateEval

@[expose] public section

namespace Lucchini.ActualG0Data

open CrownF4 G0CertificateEval PackedBinaryRows WreathLeftCoordinate

def actionCol (i : Fin 3) (j : Fin 38) : Nat :=
  (actionRows i)[j.val]?.getD 0

def actionLow (i : Fin 3) (j : Fin 8) : Nat :=
  j.val + 8 * combine j.val (List.ofFn (fun r : Fin 3 => actionCol i ⟨r.val, by omega⟩))

def actionCenter (i : Fin 3) (j : Fin 35) : Nat :=
  8 * actionCol i ⟨j.val + 3, by omega⟩

def markKey (i : Fin 3) : Nat × Nat :=
  ![(0,84), (0,148), (65,65)] i

theorem markKey_spec (i : Fin 3) : markKey i = crownKey (endpoints i) := by
  fin_cases i <;> decide

def checkMove (i : Fin 3) (x y : Nat) (p : Nat × Nat) : Bool :=
  let a := liftField i p
  mulLabel B a (phiField x p) == mulLabel B (phiField y (mulKey (markKey i) p)) a

theorem move_of_check (i : Fin 3) (x y : Nat)
    (h : ∀ q : Q, checkMove i x y (crownKey q) = true) :
    lift i * baseHom (fromPacked x) = baseHom (fromPacked y) * lift i := by
  apply eq_of_left_checks
  · change endpoints i * 1 = 1 * endpoints i
    rw [mul_one, one_mul]
  · intro q
    rw [toLeft_mul, toLeft_mul]
    change toLeft (lift i) (1*q) * toLeft (baseHom (fromPacked x)) q =
      toLeft (baseHom (fromPacked y)) (endpoints i*q) * toLeft (lift i) q
    rw [one_mul, toLeft_baseHom, toLeft_baseHom]
    simp only [lift, toLeft_ofLeft]
    change fromPacked (liftField i (crownKey q)) * fromPacked (phiField x (crownKey q)) =
      fromPacked (phiField y (crownKey (endpoints i*q))) * fromPacked (liftField i (crownKey q))
    have hm := h q
    simp only [checkMove, beq_iff_eq, markKey_spec, mulKey_spec] at hm
    have he := congrArg (unpackLabel B table_ok) hm
    rw [unpackLabel_mul, unpackLabel_mul] at he
    exact he

end Lucchini.ActualG0Data
