import Lucchini.Research.G0SharedNormalizer

namespace Lucchini.G0BadBlock
open G0PackedLeftWord G0CachedWarp G0StripedWord G0StripedArithmetic G0SharedNormalizer

def source (p : Key) (u : Nat) : Nat := (CrownF4.mulKey p (0,u)).2

def shifted (R : Key → List CachedStage) (T : Nat → Stripe) (p : Key) (u : Nat) : Stripe :=
  warpCached (R p) (T (source p u))

def fourth (a b c d : Stripe) : Stripe := stripeMul (stripeMul (stripeMul d c 256) b 256) a 256

def foldHigh (R : Key → List CachedStage) (T : Nat → Nat) (p p2 p3 : Key) (u : Nat) : Nat :=
  T u ^^^ runCached (R p) (T (source p u)) ^^^
    runCached (R p2) (T (source p2 u)) ^^^ runCached (R p3) (T (source p3 u))

def blockOK (R : Key → List CachedStage) (T : Nat → Stripe)
    (S : Nat → Fin 3 → Nat) (C : Nat → Fin 35 → Nat)
    (p p2 p3 : Key) (u : Nat) : Bool :=
  let a := T u
  let b := shifted R T p u
  let c := shifted R T p2 u
  let d := shifted R T p3 u
  if decide (fourth a b c d = zeroStripe) then
    if p2 == CrownF4.crownKey 1 then true else
      let skew := stripeMul b d 256
      (List.finRange 3).all (fun i =>
        foldHigh R (fun v => S v i) p p2 p3 u == normCorrection skew (2^i.val)) &&
      (List.finRange 35).all (fun i => foldHigh R (fun v => C v i) p p2 p3 u == 0)
  else false

end Lucchini.G0BadBlock
