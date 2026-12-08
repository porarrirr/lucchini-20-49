import Lucchini.Research.G0BadBlock
import Lucchini.Research.G0BadAffine

namespace Lucchini.G0BadBlockSound

set_option maxHeartbeats 800000

open G0BadBlock G0BadAffine G0FourfoldAffine G0CachedWarp G0FastWarp G0PackedLeftWord
  G0StripedWord G0StripedArithmetic G0SharedNormalizer G0StripedImage
  G0PackedCoordinate G0FixedDirection CrownG0Packing WreathLeftCoordinate
  G0SharedBlockChecks G0PackedNormalizer PackedBinaryRows

abbrev ValidRows (T : Nat → Stripe) :=
  ∀ q : CrownF4.Q, isStripedAt (T (CrownF4.crownKey q).2) (CrownF4.crownKey q).1

def decoded (T : Nat → Stripe) (q : CrownF4.Q) : RK :=
  let k := CrownF4.crownKey q
  readPacket rankCocycle checkRank (read (T k.2) k.1)

abbrev RouteOK (R : Key → List CachedStage) (p : CrownF4.Q) :=
  checkRoute (CrownF4.crownKey p) ((R (CrownF4.crownKey p)).map CachedStage.stage) = true

abbrev CacheOK (R : Key → List CachedStage) :=
  ∀ k s, s ∈ R k → CachedStage.Valid s

theorem source_spec (p q : CrownF4.Q) :
    source (CrownF4.crownKey p) (CrownF4.crownKey q).2 = (CrownF4.crownKey (p*q)).2 := by
  have h := congrArg Prod.snd (CrownF4.mulKey_spec p q)
  have e := congrArg Prod.snd (left_key_factors (CrownF4.crownKey p)
    (CrownF4.crownKey q).1 (CrownF4.crownKey q).2)
  exact e.symm.trans h

theorem sameLane_valid {x y : Stripe} {i : Nat} (h : sameLane x y i) :
    isStripedAt x i ↔ isStripedAt y i := by
  unfold isStripedAt isPlaneAt laneBit
  simp only [h.1,h.2.1,h.2.2.1]

theorem shifted_spec (R : Key → List CachedStage) (hR : CacheOK R)
    (T : Nat → Stripe) (p q : CrownF4.Q) (hr : RouteOK R p) (hT : ValidRows T) :
    let k := CrownF4.crownKey q
    let r := shifted R T (CrownF4.crownKey p) k.2
    isStripedAt r k.1 ∧ read r k.1 =
      read (T (CrownF4.crownKey (p*q)).2) (CrownF4.crownKey (p*q)).1 := by
  intro k r
  have hi := (crownKey_coverage q).1
  let ps := CrownF4.crownKey p
  let z := T (source ps k.2)
  have hLane := programStripe_spec ps ((R ps).map CachedStage.stage) hr z k.1 hi
  rw [← warpCached_eq (R ps) (hR ps)] at hLane
  have hs : isStripedAt z (CrownF4.mulKey ps (k.1,k.2)).1 := by
    change isStripedAt (T (source (CrownF4.crownKey p) (CrownF4.crownKey q).2))
      (CrownF4.mulKey (CrownF4.crownKey p) (CrownF4.crownKey q)).1
    rw [source_spec,CrownF4.mulKey_spec]
    exact hT (p*q)
  refine ⟨(sameLane_valid hLane).2 (warpStripe_valid ps z _ _ hi hs), ?_⟩
  change read (warpCached (R ps) z) k.1 = _
  rw [hLane.read_eq,read_warpStripe ps z k.1 k.2 hi]
  change read (T (source (CrownF4.crownKey p) (CrownF4.crownKey q).2))
    (CrownF4.mulKey (CrownF4.crownKey p) (CrownF4.crownKey q)).1 = _
  rw [source_spec,CrownF4.mulKey_spec]

theorem cachedColumn_spec (R : Key → List CachedStage) (hR : CacheOK R)
    (T : Nat → Nat) (p q : CrownF4.Q) (hr : RouteOK R p) :
    let k := CrownF4.crownKey q
    let l := CrownF4.crownKey (p*q)
    field35 (runCached (R (CrownF4.crownKey p)) (T (source (CrownF4.crownKey p) k.2))) k.1 =
      field35 (T l.2) l.1 := by
  intro k l
  rw [runCached_eq _ (hR _),runProgram_warp _ _ hr _ _ k.2 (crownKey_coverage q).1,
    warp35_spec _ _ _ _ (crownKey_coverage q).1]
  change field35 (T (source (CrownF4.crownKey p) (CrownF4.crownKey q).2))
    (CrownF4.mulKey (CrownF4.crownKey p) (CrownF4.crownKey q)).1 = _
  rw [source_spec,CrownF4.mulKey_spec]

theorem foldHigh_spec (R : Key → List CachedStage) (hR : CacheOK R) (T : Nat → Nat)
    (p q : CrownF4.Q) (h1 : RouteOK R p) (h2 : RouteOK R (p^2)) (h3 : RouteOK R (p^3)) :
    let col := fun t : CrownF4.Q => field35 (T (CrownF4.crownKey t).2) (CrownF4.crownKey t).1
    field35 (foldHigh R T (CrownF4.crownKey p) (CrownF4.crownKey (p^2))
      (CrownF4.crownKey (p^3)) (CrownF4.crownKey q).2) (CrownF4.crownKey q).1 =
      col q ^^^ col (p*q) ^^^ col ((p^2)*q) ^^^ col ((p^3)*q) := by
  intro col
  simp only [foldHigh,field35_xor,cachedColumn_spec R hR T p q h1,
    cachedColumn_spec R hR T (p^2) q h2,cachedColumn_spec R hR T (p^3) q h3,col]

theorem decoded_mul (s t : Stripe) (i : Nat) (hi : i < 256)
    (hs : isStripedAt s i) (ht : isStripedAt t i) :
    readPacket rankCocycle checkRank (read (stripeMul s t 256) i) =
      readPacket rankCocycle checkRank (read s i) * readPacket rankCocycle checkRank (read t i) := by
  rw [read_stripeMul s t 256 i hi hs.2.1 hs.2.2 ht.1 ht.2.1]
  exact (unpack_mul rankCocycle checkRank _ _ _ _
    (parity_lt _ _ _) (parity_lt _ _ _)).symm

theorem block_parts (R : Key → List CachedStage) (T : Nat → Stripe)
    (S : Nat → Fin 3 → Nat) (C : Nat → Fin 35 → Nat) (p p2 p3 : Key) (u : Nat)
    (h : blockOK R T S C p p2 p3 u = true) :
    let b := shifted R T p u
    let d := shifted R T p3 u
    fourth (T u) b (shifted R T p2 u) d = zeroStripe ∧
      (p2 ≠ CrownF4.crownKey 1 →
        (∀ i, foldHigh R (fun v => S v i) p p2 p3 u = normCorrection (stripeMul b d 256) (2^i.val)) ∧
        (∀ i, foldHigh R (fun v => C v i) p p2 p3 u = 0)) := by
  intro b d
  unfold blockOK at h
  dsimp only at h
  split at h
  next ha =>
    refine ⟨of_decide_eq_true ha,fun hn => ?_⟩
    simp only [beq_iff_eq, hn, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange,forall_true_left] at h
    exact h
  next => contradiction

theorem baseline_of_block (R : Key → List CachedStage) (hR : CacheOK R) (T : Nat → Stripe)
    (hT : ValidRows T) (p q : CrownF4.Q) (h1 : RouteOK R p)
    (h2 : RouteOK R (p^2)) (h3 : RouteOK R (p^3))
    (h : let k := CrownF4.crownKey q
      fourth (T k.2) (shifted R T (CrownF4.crownKey p) k.2)
        (shifted R T (CrownF4.crownKey (p^2)) k.2)
        (shifted R T (CrownF4.crownKey (p^3)) k.2) = zeroStripe) :
    toLeft ((ofLeft p (decoded T))^4) q = 1 := by
  let k := CrownF4.crownKey q
  let a := T k.2
  let b := shifted R T (CrownF4.crownKey p) k.2
  let c := shifted R T (CrownF4.crownKey (p^2)) k.2
  let d := shifted R T (CrownF4.crownKey (p^3)) k.2
  have hi := (crownKey_coverage q).1
  obtain ⟨hv1,hr1⟩ := shifted_spec R hR T p q h1 hT
  obtain ⟨hv2,hr2⟩ := shifted_spec R hR T (p^2) q h2 hT
  obtain ⟨hv3,hr3⟩ := shifted_spec R hR T (p^3) q h3 hT
  have hv0 : isStripedAt a k.1 := hT q
  have he := congrArg (fun s => readPacket rankCocycle checkRank (read s k.1)) h
  change readPacket rankCocycle checkRank (read (fourth a b c d) k.1) =
    readPacket rankCocycle checkRank (read zeroStripe k.1) at he
  rw [fourth, decoded_mul _ _ _ hi (stripeMul_valid _ _ _ _ (stripeMul_valid _ _ _ _ hv3 hv2) hv1) hv0,
    decoded_mul _ _ _ hi (stripeMul_valid _ _ _ _ hv3 hv2) hv1,
    decoded_mul _ _ _ hi hv3 hv2, read_zero,
    show readPacket rankCocycle checkRank (0,0) = 1 from unpack_zero _ _] at he
  change readPacket rankCocycle checkRank (read d k.1) * readPacket rankCocycle checkRank
    (read c k.1) * readPacket rankCocycle checkRank (read b k.1) * decoded T q = 1 at he
  rw [toLeft_pow_four,ofLeft_right]
  simp only [toLeft_ofLeft]
  have hh1 : readPacket rankCocycle checkRank (read b k.1) = decoded T (p*q) :=
    congrArg (readPacket rankCocycle checkRank) hr1
  have hh2 : readPacket rankCocycle checkRank (read c k.1) = decoded T (p^2*q) :=
    congrArg (readPacket rankCocycle checkRank) hr2
  have hh3 : readPacket rankCocycle checkRank (read d k.1) = decoded T (p^3*q) :=
    congrArg (readPacket rankCocycle checkRank) hr3
  rw [hh1,hh2,hh3] at he
  exact he



def cMap (C : Nat → Fin 35 → Nat) (q : CrownF4.Q) : Z →+ Z :=
  centerMap (centerCols C (CrownF4.crownKey q))

def sMap (S : Nat → Fin 3 → Nat) (q : CrownF4.Q) : V →+ Z :=
  shiftMap (shiftCols S (CrownF4.crownKey q))

private theorem coord_single {n : Nat} (i : Fin n) (g : Fin n → ZMod 2) :
    (∑ k : Fin n, Pi.single (M := fun _ => ZMod 2) i 1 k * g k) = g i := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,one_mul]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk,zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem cMap_single (C : Nat → Fin 35 → Nat) (q : CrownF4.Q) (i : Fin 35) :
    cMap C q (Pi.single i 1) = CrownG0Packing.central
      (field35 (C (CrownF4.crownKey q).2 i) (CrownF4.crownKey q).1) :=
  funext fun j => coord_single i (fun k => bit ((centerCols C (CrownF4.crownKey q) k).testBit j))

theorem sMap_single (S : Nat → Fin 3 → Nat) (q : CrownF4.Q) (i : Fin 3) :
    sMap S q (Pi.single i 1) = CrownG0Packing.central
      (field35 (S (CrownF4.crownKey q).2 i) (CrownF4.crownKey q).1) :=
  funext fun j => coord_single i (fun k => bit ((shiftCols S (CrownF4.crownKey q) k).testBit j))

theorem low_single (i : Fin 3) : low (2^i.val) = (Pi.single i 1 : V) :=
  congrArg BinaryCocycleGroup.base (G0Normalizer.lowBasis_unpack rankCocycle checkRank i)

theorem skew_correction (s t : Stripe) (i : Fin 3) (n : Nat) (hn : n < 256)
    (hs : isStripedAt s n) (ht : isStripedAt t n) :
    let a : V := Pi.single i 1
    let b := (readPacket rankCocycle checkRank (read s n)).base +
      (readPacket rankCocycle checkRank (read t n)).base
    let B := cocycleOfCheck rankCocycle checkRank
    CrownG0Packing.central (field35 (normCorrection (stripeMul s t 256) (2^i.val)) n) =
      B.eval a b + B.eval b a := by
  intro a b B
  have hv := stripeMul_valid s t 256 n hs ht
  have hb := congrArg BinaryCocycleGroup.base (decoded_mul s t n hn hs ht)
  change low (read (stripeMul s t 256) n).1 = b at hb
  have hsval : (read (stripeMul s t 256) n).1 < 8 := parity_lt _ _ _
  have haval : 2^i.val < 8 := by fin_cases i <;> decide
  have heB (x y : V) : B.eval x y =
      CrownG0Packing.central (rankCocycle (enc3 x) (enc3 y)) := rfl
  have ha : low (2^i.val) = a := low_single i
  have ha' : enc3 a = 2^i.val := ha ▸ enc3_low_of_lt _ haval
  have hb' : enc3 b = (read (stripeMul s t 256) n).1 := hb ▸ enc3_low_of_lt _ hsval
  rw [normCorrection_spec _ _ _ hn hv,central_xor,heB,heB,ha',hb',add_comm]

private theorem sum_rev (a b c d : Z) : a+d+c+b = a+b+c+d := by abel

theorem high_zero (R : Key → List CachedStage) (hR : CacheOK R) (C : Nat → Fin 35 → Nat)
    (p q : CrownF4.Q) (h1 : RouteOK R p) (h2 : RouteOK R (p^2)) (h3 : RouteOK R (p^3))
    (s : CrownF4.Q → V →+ Z) (b : V) (i : Fin 35)
    (h : foldHigh R (fun v => C v i) (CrownF4.crownKey p) (CrownF4.crownKey (p^2))
      (CrownF4.crownKey (p^3)) (CrownF4.crownKey q).2 = 0) :
    sumLinear (cMap C) s p q b (0,Pi.single i 1) = 0 := by
  have hh := congrArg (fun x => CrownG0Packing.central (field35 x (CrownF4.crownKey q).1)) h
  change CrownG0Packing.central (field35 (foldHigh R (fun v => C v i)
    (CrownF4.crownKey p) (CrownF4.crownKey (p^2)) (CrownF4.crownKey (p^3))
    (CrownF4.crownKey q).2) (CrownF4.crownKey q).1) = CrownG0Packing.central (field35 0 _) at hh
  rw [foldHigh_spec R hR _ p q h1 h2 h3] at hh
  simp only [central_xor,show ∀ i, field35 0 i = 0 by simp [field35],central_zero] at hh
  calc
    _ = CrownG0Packing.central (field35 (C (CrownF4.crownKey q).2 i) (CrownF4.crownKey q).1) +
      CrownG0Packing.central (field35 (C (CrownF4.crownKey (p*q)).2 i) (CrownF4.crownKey (p*q)).1) +
      CrownG0Packing.central (field35 (C (CrownF4.crownKey (p^2*q)).2 i) (CrownF4.crownKey (p^2*q)).1) +
      CrownG0Packing.central (field35 (C (CrownF4.crownKey (p^3*q)).2 i) (CrownF4.crownKey (p^3*q)).1) := by
      simp only [sumLinear,AddMonoidHom.coe_mk,ZeroHom.coe_mk,cMap_single,map_zero,
        (cocycleOfCheck rankCocycle checkRank).zero_left,(cocycleOfCheck rankCocycle checkRank).zero_right,
        add_zero]
      exact sum_rev _ _ _ _
    _ = 0 := hh

theorem low_zero (R : Key → List CachedStage) (hR : CacheOK R)
    (T : Nat → Stripe) (hT : ValidRows T) (S : Nat → Fin 3 → Nat)
    (p q : CrownF4.Q) (h1 : RouteOK R p) (h2 : RouteOK R (p^2)) (h3 : RouteOK R (p^3))
    (c : CrownF4.Q → Z →+ Z) (i : Fin 3)
    (h : let k := CrownF4.crownKey q
      foldHigh R (fun v => S v i) (CrownF4.crownKey p) (CrownF4.crownKey (p^2))
        (CrownF4.crownKey (p^3)) k.2 =
      normCorrection (stripeMul (shifted R T (CrownF4.crownKey p) k.2)
        (shifted R T (CrownF4.crownKey (p^3)) k.2) 256) (2^i.val)) :
    sumLinear c (sMap S) p q ((decoded T (p*q)).base + (decoded T (p^3*q)).base)
      (Pi.single i 1,0) = 0 := by
  let k := CrownF4.crownKey q
  let r1 := shifted R T (CrownF4.crownKey p) k.2
  let r3 := shifted R T (CrownF4.crownKey (p^3)) k.2
  let a : V := Pi.single i 1
  let b : V := (decoded T (p*q)).base + (decoded T (p^3*q)).base
  let B := cocycleOfCheck rankCocycle checkRank
  have hh := congrArg (fun x => CrownG0Packing.central (field35 x k.1)) h
  change CrownG0Packing.central (field35 (foldHigh R (fun v => S v i)
    (CrownF4.crownKey p) (CrownF4.crownKey (p^2)) (CrownF4.crownKey (p^3)) k.2) k.1) =
      CrownG0Packing.central (field35 (normCorrection (stripeMul r1 r3 256) (2^i.val)) k.1) at hh
  obtain ⟨hv1,hr1⟩ := shifted_spec R hR T p q h1 hT
  obtain ⟨hv3,hr3⟩ := shifted_spec R hR T (p^3) q h3 hT
  have hs := skew_correction r1 r3 i k.1 (crownKey_coverage q).1 hv1 hv3
  change _ = B.eval a ((readPacket rankCocycle checkRank (read r1 k.1)).base +
      (readPacket rankCocycle checkRank (read r3 k.1)).base) +
    B.eval ((readPacket rankCocycle checkRank (read r1 k.1)).base +
      (readPacket rankCocycle checkRank (read r3 k.1)).base) a at hs
  change read r1 k.1 = _ at hr1
  change read r3 k.1 = _ at hr3
  rw [hr1,hr3] at hs
  change _ = B.eval a b + B.eval b a at hs
  rw [foldHigh_spec R hR _ p q h1 h2 h3,hs] at hh
  simp only [central_xor] at hh
  have he : sMap S q a + sMap S (p^3*q) a + sMap S (p^2*q) a + sMap S (p*q) a =
      B.eval a b + B.eval b a := by
    simp only [a,sMap_single]
    exact (sum_rev _ _ _ _).trans hh
  change sumLinear c (sMap S) p q b (a,0) = 0
  change _ + (sMap S q a + sMap S (p^3*q) a + sMap S (p^2*q) a + sMap S (p*q) a) +
    B.eval a b + B.eval b a = 0
  simp only [map_zero,add_zero,zero_add,he]
  calc
    (B.eval a b + B.eval b a) + B.eval a b + B.eval b a =
        (B.eval a b + B.eval b a) + (B.eval a b + B.eval b a) := by abel
    _ = 0 := B.two_center _



theorem fourth_of_blocks (R : Key → List CachedStage) (hR : CacheOK R)
    (T : Nat → Stripe) (hT : ValidRows T) (S : Nat → Fin 3 → Nat) (C : Nat → Fin 35 → Nat)
    (hC : ∀ q : CrownF4.Q, combine markedDirection
      (List.ofFn (centerCols C (CrownF4.crownKey q))) = markedDirection)
    (p : CrownF4.Q) (hp : p^4 = 1)
    (h1 : RouteOK R p) (h2 : RouteOK R (p^2)) (h3 : RouteOK R (p^3))
    (h : ∀ u ∈ complementCodes, blockOK R T S C (CrownF4.crownKey p)
      (CrownF4.crownKey (p^2)) (CrownF4.crownKey (p^3)) u = true)
    (x : RK) :
    (embedBase (coord S C hC) x * ofLeft p (decoded T))^4 = 1 := by
  have hF : ∀ q k, coord S C hC q k = lift k.base (cMap C q k.central + sMap S q k.base) :=
    fun _ _ => rfl
  have hBase (q : CrownF4.Q) : toLeft ((ofLeft p (decoded T))^4) q = 1 :=
    baseline_of_block R hR T hT p q h1 h2 h3
      (block_parts _ _ _ _ _ _ _ _ (h _ (crownKey_coverage q).2)).1
  by_cases hp2 : p^2 = 1
  · exact coset_four_of_involution_base _ _ _ hF p hp2 _ hBase x
  · have hn : CrownF4.crownKey (p^2) ≠ CrownF4.crownKey 1 :=
      fun he => hp2 (CrownF4.crownKey_injective he)
    have hr (q : CrownF4.Q) := (block_parts _ _ _ _ _ _ _ _ (h _ (crownKey_coverage q).2)).2 hn
    exact coset_four_of_axes _ _ _ hF p hp _ hBase
      (fun q i => low_zero R hR T hT S p q h1 h2 h3 _ i ((hr q).1 i))
      (fun q i => high_zero R hR C p q h1 h2 h3 _ _ i ((hr q).2 i)) x

variable {I : Type*}

theorem cached_rows_decode (R : Key → List CachedStage) (hR : CacheOK R)
    (g : I → CrownF4.Q) (T : I → Nat → Stripe)
    (hT : ∀ l, ValidRows (T l)) (w : List I)
    (hRoute : (routesOK (CrownF4.crownKey ∘ g) (fun k => (R k).map CachedStage.stage)
      (CrownF4.crownKey 1) w).2 = true)
    (q : CrownF4.Q) :
    let row := fun u => (evalCached (CrownF4.crownKey ∘ g) T R u w).2
    isStripedAt (row (CrownF4.crownKey q).2) (CrownF4.crownKey q).1 ∧
      decoded row q = toLeft (word rankCocycle checkRank g CrownF4.crownKey (labels T) w) q := by
  intro row
  let k := CrownF4.crownKey q
  let g' := CrownF4.crownKey ∘ g
  have hd := evalCached_eq g' T R hR k.2 w
  have ha := (evalFast_spec g' T (fun k => (R k).map CachedStage.stage)
    k.2 k.1 (crownKey_coverage q).1 w hRoute).2.2
  have hs : sameLane (evalCached g' T R k.2 w).2 (evalBlock g' T k.2 w).2 k.1 :=
    hd.symm ▸ ha
  have hb := (evalBlock_spec g T hT q w).2
  refine ⟨(sameLane_valid hs).2 hb.1,?_⟩
  have hj := congrArg (readPacket rankCocycle checkRank) (hs.read_eq.trans hb.2)
  exact hj.trans (crown_walk_spec rankCocycle checkRank g (labels T)
    (fun l q => labels_low T l (CrownF4.crownKey q)) q w).2.2

theorem word_right (g : I → CrownF4.Q) (T : I → Nat → Stripe) (w : List I) :
    (word rankCocycle checkRank g CrownF4.crownKey (labels T) w).right = (w.map g).prod := by
  change ((SemidirectProduct.rightHom : LabelledWreath CrownF4.Q RK →* CrownF4.Q)
    ((w.map fun a => ofLeft (g a) (fun q => readPacket rankCocycle checkRank
      (labels T a (CrownF4.crownKey q)))).prod)) = _
  rw [map_list_prod,List.map_map]
  rfl

end Lucchini.G0BadBlockSound
