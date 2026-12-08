module

public import Lucchini.Research.G0CertificateWords
public import Lucchini.Research.G0ActualBase

@[expose] public section

namespace Lucchini.G0CertificateChecks

open CrownF4 WreathLeftCoordinate G0CertificateEval G0CertificateWords
open ActualG0Data (B table_ok K liftField baseHom fromPacked phiField toLeft_baseHom)

abbrev Wreath := LabelledWreath Q K

/-- The scorer's lift order is 3, 5, X, whereas the checked crown words use X, 3, 5. -/
def inLabel (i : Fin 3) (p : Key) : Nat :=
  liftField ⟨(i.val+2)%3, Nat.mod_lt _ (by decide)⟩ p

theorem inputLift (i : Fin 3) :
    G0CertificateEval.lift B table_ok inLabel i =
      ActualG0Data.lift ⟨(i.val+2)%3, Nat.mod_lt _ (by decide)⟩ := by
  fin_cases i <;> rfl

def evalWord (w : Word) : Wreath := eval B table_ok inLabel w

def readWord (p : Key) (w : Word) : Nat := (walk B inLabel p w).2

theorem readWord_spec (q : Q) (w : Word) :
    fromPacked (readWord (crownKey q) w) = toLeft (evalWord w) q :=
  (walk_spec B table_ok inLabel q w).2

def relatorCheck (w : Word) (c r : Nat) : Bool :=
  checkRow (fun p => readWord p w == phiField c p) r

theorem relator_of_checks (w : Word) (c : Nat)
    (hend : (walk B inLabel (0,65) w).1 = (0,65))
    (hrows : ∀ r ∈ rowKeys, relatorCheck w c r = true) :
    evalWord w = baseHom (fromPacked c) := by
  apply eq_of_left_checks
  · exact eval_right_of_check B table_ok inLabel w 1 (hend.trans identity_key.symm)
  · intro v
    rw [← readWord_spec, toLeft_baseHom]
    exact congrArg fromPacked (beq_iff_eq.mp (checkRows_sound _ hrows v))

def fiberLabel (q : Key) (w : Word) (c : Nat) (p : Key) : Nat :=
  mulLabel B (phiField c (mulKey q p)) (readWord p w)

theorem fiberLabel_spec (w : Word) (q : Q) (c : Nat)
    (hend : (evalWord w).right = q) (v : Q) :
    fromPacked (fiberLabel (crownKey q) w c (crownKey v)) =
      toLeft (baseHom (fromPacked c) * evalWord w) v := by
  change unpackLabel B table_ok (mulLabel B
    (phiField c (mulKey (crownKey q) (crownKey v))) (readWord (crownKey v) w)) = _
  rw [unpackLabel_mul, mulKey_spec, toLeft_mul, hend, toLeft_baseHom, ← readWord_spec]
  rfl

def fiberCheck (w : Word) (q : Key) (c r : Nat) : Bool :=
  checkRow (fun p => powLabel B q (fiberLabel q w c) p 4 == 0) r

theorem fiber_of_checks (w : Word) (q : Q) (c : Nat)
    (hend : (walk B inLabel (0,65) w).1 = crownKey q) (hq : q^4 = 1)
    (hrows : ∀ r ∈ rowKeys, fiberCheck w (crownKey q) c r = true) :
    (baseHom (fromPacked c) * evalWord w)^4 = 1 := by
  let t := baseHom (fromPacked c) * evalWord w
  have he : (evalWord w).right = q := eval_right_of_check B table_ok inLabel w q hend
  have ht : t.right = q := by
    change (1 : Q) * (evalWord w).right = q
    rw [one_mul, he]
  apply pow_eq_one_of_packed_checks B table_ok t (fiberLabel (crownKey q) w c) (fiberLabel_spec w q c he)
  · rwa [ht]
  · rwa [ht]

end Lucchini.G0CertificateChecks
