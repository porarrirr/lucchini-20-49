import Lucchini.Research.G0SharedSigned

namespace Lucchini.G0SharedNormalizer

open CrownG0Packing G0CachedWarp G0FastWarp G0StripedImage G0StripedWord G0FixedDirection
  G0StripedArithmetic G0PackedLeftWord G0PackedCoordinate G0PackedNormalizer G0Normalizer
  G0SharedSigned G0SharedBlockChecks LabelledCayleyReplay

def normCorrection (s : Stripe) (a : Nat) : Nat :=
  ((if a.testBit 0 then s.bit2 else 0) ^^^ (if a.testBit 2 then s.bit0 else 0)) &&&
    repeat35 markedDirection 256

theorem normCorrection_spec (s : Stripe) (a i : Nat) (hi : i < 256)
    (hs : isStripedAt s i) :
    field35 (normCorrection s a) i =
      rankCocycle (read s i).1 a ^^^ rankCocycle a (read s i).1 := by
  unfold normCorrection
  rw [field35_and, field35_xor, field35_repeat _ _ _ (by decide) hi]
  have split (b : Bool) (x : Nat) : field35 (if b then x else 0) i =
      if b then field35 x i else 0 := by cases b <;> simp [field35]
  rw [split,split]
  change ((if a.testBit 0 then field35 s.bit2 i else 0) ^^^
    (if a.testBit 2 then field35 s.bit0 i else 0)) &&& markedDirection = _
  have h0 := hs.1
  have h2 := hs.2.2
  unfold isPlaneAt at h0 h2
  rw [h0,h2]
  change _ = rankCocycle (packParity (laneBit s.bit0 i) (laneBit s.bit1 i) (laneBit s.bit2 i)) a ^^^ _
  -- Expand the two ordered cocycle values; their common bit-1 term cancels.
  unfold rankCocycle
  have ht0 (b c d : Bool) : (packParity b c d).testBit 0 = b := by
    cases b <;> cases c <;> cases d <;> decide
  have ht1 (b c d : Bool) : (packParity b c d).testBit 1 = c := by
    cases b <;> cases c <;> cases d <;> decide
  have ht2 (b c d : Bool) : (packParity b c d).testBit 2 = d := by
    cases b <;> cases c <;> cases d <;> decide
  simp only [ht0,ht1,ht2, G0StripedArithmetic.read]
  cases laneBit s.bit0 i <;> cases laneBit s.bit1 i <;> cases laneBit s.bit2 i <;>
    cases a.testBit 0 <;> cases a.testBit 1 <;> cases a.testBit 2 <;> decide

def normalizerRow (m : Key) (s : Stripe) (P : List CachedStage)
    (S : Nat → Fin 3 → Nat) (C : Nat → Fin 35 → Nat) (j a u v : Nat) : Prop :=
  highImage (List.ofFn (S j)) (List.ofFn (C j)) a u =
    runCached P (highImage (List.ofFn (S (CrownF4.mulKey m (0,j)).2))
      (List.ofFn (C (CrownF4.mulKey m (0,j)).2)) a v) ^^^ normCorrection s a

theorem coordinate_high_field35 (S : Nat → Fin 3 → Nat) (C : Nat → Fin 35 → Nat)
    (j a u i : Nat) :
    field35 (highImage (List.ofFn (S j)) (List.ofFn (C j)) a u) i =
      highImage (List.ofFn (shiftCols S (i,j))) (List.ofFn (centerCols C (i,j))) a u := by
  simp only [highImage,field35_xor,field35_combine,List.map_ofFn]
  rfl

theorem point_from_normalizerRow (g : CrownF4.Q) (T : Nat → Stripe)
    (hT : ∀ q, isStripedAt (T (CrownF4.crownKey q).2) (CrownF4.crownKey q).1)
    (S : Nat → Fin 3 → Nat) (C : Nat → Fin 35 → Nat)
    (hC : ∀ q : CrownF4.Q, PackedBinaryRows.combine markedDirection
      (List.ofFn (centerCols C (CrownF4.crownKey q))) = markedDirection)
    (P : List CachedStage) (hP : ∀ s ∈ P, CachedStage.Valid s)
    (route : checkRoute (CrownF4.crownKey g) (P.map CachedStage.stage) = true)
    (a u v : Nat) (ha : a < 8)
    (hRows : ∀ j ∈ complementCodes, normalizerRow (CrownF4.crownKey g) (T j) P S C j a u v)
    (q : CrownF4.Q) :
    readPacket rankCocycle checkRank (read (T (CrownF4.crownKey q).2) (CrownF4.crownKey q).1) *
      coord S C hC q (unpack rankCocycle checkRank a u) =
    coord S C hC (g*q) (unpack rankCocycle checkRank a v) *
      readPacket rankCocycle checkRank (read (T (CrownF4.crownKey q).2) (CrownF4.crownKey q).1) := by
  let k := CrownF4.crownKey q
  let m := CrownF4.crownKey g
  let r := read (T k.2) k.1
  let b := (CrownF4.mulKey m (0,k.2)).2
  have hkey := CrownF4.mulKey_spec g q
  have hb : (CrownF4.crownKey (g*q)).2 = b := by
    rw [← hkey]
    have e := congrArg Prod.snd (left_key_factors m k.1 k.2)
    exact e
  obtain ⟨hi,hj⟩ := crownKey_coverage q
  have he := congrArg (fun x => field35 x k.1) (hRows k.2 hj)
  change field35 (highImage (List.ofFn (S k.2)) (List.ofFn (C k.2)) a u) k.1 =
    field35 (runCached P (highImage (List.ofFn (S b)) (List.ofFn (C b)) a v) ^^^
      normCorrection (T k.2) a) k.1 at he
  rw [field35_xor, coordinate_high_field35, runCached_eq _ hP,
    runProgram_warp m _ route _ _ k.2 hi, warp35_spec _ _ _ _ hi,
    coordinate_high_field35, hkey, normCorrection_spec _ _ _ hi (hT q)] at he
  change highImage (List.ofFn (shiftCols S k)) (List.ofFn (centerCols C k)) a u =
    highImage (List.ofFn (shiftCols S ((CrownF4.crownKey (g*q)).1,b)))
      (List.ofFn (centerCols C ((CrownF4.crownKey (g*q)).1,b))) a v ^^^ _ at he
  rw [← hb] at he
  exact fixed_hom_normalizer_point rankCocycle checkRank markedDirection checkRankDir
    _ _ _ _ (hC q) (hC (g*q)) r.1 r.2 a u v (labels_low (fun (_ : Unit) => T) () k) ha he

theorem normalize_from_all_rows (g : CrownF4.Q) (T : Nat → Stripe)
    (hT : ∀ q, isStripedAt (T (CrownF4.crownKey q).2) (CrownF4.crownKey q).1)
    (S : Nat → Fin 3 → Nat) (C : Nat → Fin 35 → Nat)
    (hC : ∀ q : CrownF4.Q, PackedBinaryRows.combine markedDirection
      (List.ofFn (centerCols C (CrownF4.crownKey q))) = markedDirection)
    (P : List CachedStage) (hP : ∀ s ∈ P, CachedStage.Valid s)
    (route : checkRoute (CrownF4.crownKey g) (P.map CachedStage.stage) = true)
    (L : Fin 3 → Nat) (H : Fin 35 → Nat)
    (lowRows : ∀ i : Fin 3, ∀ j ∈ complementCodes,
      normalizerRow (CrownF4.crownKey g) (T j) P S C j (2^i.val) 0 (L i))
    (highRows : ∀ i : Fin 35, ∀ j ∈ complementCodes,
      normalizerRow (CrownF4.crownKey g) (T j) P S C j 0 (2^i.val) (H i)) :
    WreathLeftCoordinate.ofLeft g (fun q => readPacket rankCocycle checkRank
        (read (T (CrownF4.crownKey q).2) (CrownF4.crownKey q).1)) ∈
      Subgroup.normalizer ((embedBase (coord S C hC)).range : Set _) := by
  apply mem_normalizer_of_basis _ _ _ _ (kernel_basis_generates rankCocycle checkRank)
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · refine ⟨unpack rankCocycle checkRank (2^i.val) (L i), fun q => ?_⟩
    rw [← lowBasis_unpack]
    exact point_from_normalizerRow g T hT S C hC P hP route _ _ _
      (by fin_cases i <;> decide) (lowRows i) q
  · refine ⟨unpack rankCocycle checkRank 0 (H i), fun q => ?_⟩
    rw [← centerBasis_unpack]
    exact point_from_normalizerRow g T hT S C hC P hP route _ _ _
      (by decide) (highRows i) q

end Lucchini.G0SharedNormalizer
