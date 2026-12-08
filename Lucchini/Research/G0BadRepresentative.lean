import Lucchini.Research.G0BadBlockSound
import Lucchini.Research.G0BadOrbitCover

namespace Lucchini.G0BadRepresentative

open G0CandidateKernel G0SharedEndpoint G0SharedSigned G0ShortWordBridge
  G0CachedWarp G0FastWarp G0PackedLeftWord G0StripedWord G0StripedArithmetic G0BadOrbitCover
  G0BadBlock G0BadBlockSound G0BadAffine G0StripedImage G0FixedDirection CrownG0Packing G0PackedCoordinate
  WreathLeftCoordinate PackedBinaryRows LabelledCayleyReplay

abbrev Letter3 := Letter (Fin 3)

def digitWord (d : Nat) : List Letter3 :=
  if d = 1 then [(1,false)] else if d = 2 then [(2,false)]
  else if d = 3 then [(0,false)] else []

def decodeWord : Nat → Nat → List Letter3
  | 0, _ => []
  | n+1, w => digitWord (w % 4) ++ decodeWord n (w / 4)

theorem digit_eval (d : Nat) :
    ((digitWord d).map (signed CrownF4.marks)).prod = markDigit d := by
  by_cases h1 : d = 1
  · simp [digitWord,markDigit,h1,signed,CrownF4.marks,g0Marks]
  by_cases h2 : d = 2
  · simp [digitWord,markDigit,h2,signed,CrownF4.marks,g0Marks]
  by_cases h3 : d = 3
  · simp [digitWord,markDigit,h3,signed,CrownF4.marks,g0Marks]
  · simp [digitWord,markDigit,h1,h2,h3]

theorem decode_eval (n d : Nat) :
    ((decodeWord n d).map (signed CrownF4.marks)).prod = evalWord n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp only [decodeWord,List.map_append,List.prod_append,digit_eval,ih,evalWord]

theorem lift_value (F : CrownF4.Q → RK →* RK) (T : Letter3 → Nat → Stripe)
    (hT : ∀ l, ofLeft (signed CrownF4.marks l) (fun q =>
      readPacket rankCocycle checkRank (labels T l (CrownF4.crownKey q))) =
      signed (G0SharedEndpoint.L T) l)
    (w : List Letter3) :
    (evaluate (liftIn F (G0SharedEndpoint.L T)) w).val =
      word rankCocycle checkRank (signed CrownF4.marks) CrownF4.crownKey (labels T) w := by
  change ((Ext F (G0SharedEndpoint.L T)).subtype (evaluate (liftIn F (G0SharedEndpoint.L T)) w)) = _
  rw [map_evaluate,signed_word_spec CrownF4.marks T hT]
  rfl

theorem coset_four (F : CrownF4.Q → RK →* RK) (T : Letter3 → Nat → Stripe)
    (hker : (project F (G0SharedEndpoint.L T)).ker =
      (embedBase F).range.subgroupOf (Ext F (G0SharedEndpoint.L T)))
    (t y : Ext F (G0SharedEndpoint.L T))
    (hy : project F (G0SharedEndpoint.L T) y = project F (G0SharedEndpoint.L T) t)
    (ht : ∀ x, (embedBase F x * t.val)^4 = 1) : y^4 = 1 := by
  let p := project F (G0SharedEndpoint.L T)
  have hk : y*t⁻¹ ∈ p.ker := by
    change p (y*t⁻¹) = 1
    rw [map_mul,map_inv,show p y = p t from hy,mul_inv_cancel]
  rw [show p.ker = _ from hker] at hk
  obtain ⟨x,hx⟩ := hk
  change embedBase F x = y.val*t.val⁻¹ at hx
  apply Subtype.ext
  change y.val^4 = 1
  rw [show y.val = embedBase F x * t.val by rw [hx,inv_mul_cancel_right]]
  exact ht x

/-- Translate the checked word, block and quotient data into fourth
power vanishing for every lift of a single representative. -/
theorem representative_four
    (R : Key → List CachedStage) (hR : CacheOK R) (T : Letter3 → Nat → Stripe)
    (hT : ∀ l, ValidRows (T l))
    (hinv : ∀ l, ofLeft (signed CrownF4.marks l) (fun q =>
      readPacket rankCocycle checkRank (labels T l (CrownF4.crownKey q))) =
      signed (G0SharedEndpoint.L T) l)
    (S : Nat → Fin 3 → Nat) (C : Nat → Fin 35 → Nat)
    (hC : ∀ q : CrownF4.Q, combine markedDirection
      (List.ofFn (centerCols C (CrownF4.crownKey q))) = markedDirection)
    (hker : (project (coord S C hC) (G0SharedEndpoint.L T)).ker =
      (embedBase (coord S C hC)).range.subgroupOf (Ext (coord S C hC) (G0SharedEndpoint.L T)))
    (n code : Nat) (w : List Letter3) (hw : w = decodeWord n code)
    (hp : (evalWord n code)^4 = 1)
    (h1 : RouteOK R (evalWord n code)) (h2 : RouteOK R ((evalWord n code)^2))
    (h3 : RouteOK R ((evalWord n code)^3))
    (hwa : (routesOK (CrownF4.crownKey ∘ signed CrownF4.marks)
      (fun k => (R k).map CachedStage.stage) (CrownF4.crownKey 1) w).2 = true)
    (h : ∀ u ∈ complementCodes, blockOK R
      (fun j => (evalCached (CrownF4.crownKey ∘ signed CrownF4.marks) T R j w).2)
      S C (CrownF4.crownKey (evalWord n code)) (CrownF4.crownKey ((evalWord n code)^2))
      (CrownF4.crownKey ((evalWord n code)^3)) u = true)
    (y : Ext (coord S C hC) (G0SharedEndpoint.L T))
    (hy : project (coord S C hC) (G0SharedEndpoint.L T) y = evalWord n code) : y^4 = 1 := by
  let F := coord S C hC
  let t := evaluate (liftIn F (G0SharedEndpoint.L T)) w
  let p := evalWord n code
  let row := fun j => (evalCached (CrownF4.crownKey ∘ signed CrownF4.marks) T R j w).2
  let W := word rankCocycle checkRank (signed CrownF4.marks) CrownF4.crownKey (labels T) w
  have ht : t.val = W := lift_value F T hinv w
  have hpW : W.right = p := by
    change (word rankCocycle checkRank (signed CrownF4.marks) CrownF4.crownKey (labels T) w).right = _
    rw [word_right,hw,decode_eval]
  have hpr : project F (G0SharedEndpoint.L T) t = p := by
    change t.val.right = _
    rw [ht,hpW]
  have hRows (q : CrownF4.Q) := cached_rows_decode R hR (signed CrownF4.marks) T hT w hwa q
  have hTW : ofLeft p (decoded row) = W := by
    conv_rhs => rw [← ofLeft_toLeft W,hpW]
    congr 1
    funext q
    exact (hRows q).2
  apply coset_four F T hker t y (hy.trans hpr.symm)
  intro x
  rw [ht,← hTW]
  exact fourth_of_blocks R hR row (fun q => (hRows q).1) S C hC p hp h1 h2 h3 h x

end Lucchini.G0BadRepresentative
