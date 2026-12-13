module

public import SarvateZhang.HoleStarLayers
public import SarvateZhang.STS

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- A triangle packing supported on distinct difference classes supplies
the edges retired from each star color. -/
theorem starPartition_of_retired_classes
    {s q : ℕ} [NeZero q] (hq : q % 2 = 1) (hs : s % 2 = 0)
    (D : Finset ℕ) (hD : D ⊆ Finset.Icc 1 ((q - 1) / 2))
    (hsize : q + (3 + 2 * D.card) = s) (hres : (3 + 2 * D.card) % 6 = 3)
    (R : Blocks (ZMod q)) (hR : IsTripleSystem R)
    (hcount : ∀ {x y : ZMod q}, x ≠ y →
      pairMultiplicity R x y = ∑ d ∈ D, diffCount (d : ZMod q) x y) :
    NewPairPartition 1 s q (· = .star) := by
  classical
  let B := D × Bool
  letI : DecidableEq B := inferInstanceAs (DecidableEq (D × Bool))
  letI : DecidableEq (ZMod q) := ZMod.decidableEq q
  have hcb : Fintype.card B = 2 * D.card := by
    simp [B, Fintype.card_prod, Fintype.card_coe, Nat.mul_comm]
  let signed : Option B → ZMod q
    | none => 0
    | some (d, false) => (d.val : ZMod q)
    | some (d, true) => -(d.val : ZMod q)
  have hsmall (d : D) : 1 ≤ d.val ∧ d.val ≤ (q - 1) / 2 := Finset.mem_Icc.mp (hD d.property)
  have hpos (d : D) : (d.val : ZMod q) ≠ 0 :=
    zmod_natCast_ne_zero (hsmall d).1 (by have := hsmall d; omega)
  have hval (d : D) : (d.val : ZMod q).val = d.val :=
    ZMod.val_natCast_of_lt (by have := hsmall d; omega)
  have hvalNeg (d : D) : (-(d.val : ZMod q)).val = q - d.val := by
    rw [zmod_val_neg_of_ne _ (hpos d), hval]
  have hinj : Function.Injective signed := by
    intro a b h
    rcases a with _ | ⟨a, a'⟩ <;> rcases b with _ | ⟨b, b'⟩
    · rfl
    · cases b' <;> simp [signed, hpos b, Ne.symm (hpos b)] at h
    · cases a' <;> simp [signed, hpos a] at h
    · have hab := congrArg ZMod.val h
      have ha := hsmall a
      have hb := hsmall b
      cases a' <;> cases b' <;> simp only [signed, hval, hvalNeg] at hab
      · have he : a = b := Subtype.ext hab
        rw [he]
      · omega
      · omega
      · have he : a = b := Subtype.ext (by omega)
        rw [he]
  let de := Equiv.ofBijective _ (zmod_double_bijective (n := q) (by rw [Nat.odd_iff]; exact hq))
  let off : Option B ↪ ZMod q := ⟨de.symm ∘ signed, de.symm.injective.comp hinj⟩
  have hdouble (x : Option B) : off x + off x = signed x := de.apply_symm_apply _
  have hz : off none = 0 := de.injective (by change off none + off none = 0 + 0; rw [hdouble]; simp [signed])
  have hneg (b : Option B) : -off b ∈ Set.range off := by
    rcases b with _ | ⟨d, bit⟩
    · exact ⟨none, by rw [hz, neg_zero]⟩
    · refine ⟨some (d, !bit), de.injective ?_⟩
      change off (some (d, !bit)) + off (some (d, !bit)) = -off (some (d, bit)) + -off (some (d, bit))
      rw [← neg_add, hdouble, hdouble]
      cases bit <;> simp [signed]
  let e : (Fin 3 ⊕ B) ≃ Fin (3 + 2 * D.card) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcb])
  obtain ⟨S, hS⟩ := sts_exists (v := 3 + 2 * D.card) (Or.inr hres)
  let f : Fin (3 + 2 * D.card) ↪ ZMod q ⊕ (Fin 3 ⊕ B) :=
    e.symm.toEmbedding.trans Function.Embedding.inr
  let T := liftOld (W := Fin 3 ⊕ B) R + S.map (Finset.map f)
  have hnot (x : ZMod q) : (Sum.inl x : ZMod q ⊕ (Fin 3 ⊕ B)) ∉ Set.range f := by
    rintro ⟨i, hi⟩
    cases hi
  have hcard : Fintype.card (ZMod q) + (3 + Fintype.card B) = s := by
    rw [ZMod.card, hcb, hsize]
  have hp := starPartition_of_symmetric_offsets hcard hs off hz hneg de.bijective T
    ((isTripleSystem_liftOld hR).add ((isTripleSystem_map _ _).mpr hS.1))
  rw [ZMod.card] at hp
  apply hp
  · intro x y hxy
    change pairMultiplicity (liftOld R + S.map (Finset.map f)) _ _ = _
    rw [pairMultiplicity_add, liftOld_inl, pairMultiplicity_map_of_not_mem_range f S (hnot x),
      add_zero, hcount hxy, show (fun b => off b + off b) = signed from funext hdouble]
    have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have he (d : ℕ) : diffCount (d : ZMod q) x y =
        (if (d : ZMod q) = x - y then 1 else 0) +
        (if -(d : ZMod q) = x - y then 1 else 0) := by
      unfold diffCount
      rw [add_comm]
      congr 1
      apply if_congr _ rfl rfl
      constructor <;> intro h <;> linear_combination -h
    simp only [he]
    by_cases hr : x - y ∈ Set.range signed
    · rw [ite_eq_left hr]
      obtain ⟨b, hb⟩ := hr
      rcases b with _ | ⟨d, bit⟩
      · exact (hdiff hb.symm).elim
      · have hplus (a : D) : ((a.val : ZMod q) = x - y) ↔ some (a, false) = some (d, bit) :=
          ⟨fun hv => hinj (hv.trans hb.symm), fun hv => (congrArg signed hv).trans hb⟩
        have hminus (a : D) : (-(a.val : ZMod q) = x - y) ↔ some (a, true) = some (d, bit) :=
          ⟨fun hv => hinj (hv.trans hb.symm), fun hv => (congrArg signed hv).trans hb⟩
        rw [← Finset.sum_attach]
        cases bit <;> simp [hplus, hminus]
    · rw [ite_eq_right hr]
      apply Finset.sum_eq_zero
      intro d hd
      have hi : (d : ZMod q) ≠ x - y := fun hv => hr ⟨some (⟨d, hd⟩, false), hv⟩
      have hj : -(d : ZMod q) ≠ x - y := fun hv => hr ⟨some (⟨d, hd⟩, true), hv⟩
      simp [hi, hj]
  · intro x y
    change pairMultiplicity (liftOld R + S.map (Finset.map f)) _ _ = 0
    rw [pairMultiplicity_add, liftOld_inl_inr, pairMultiplicity_map_of_not_mem_range f S (hnot x)]
  · intro x y hxy
    change pairMultiplicity (liftOld R + S.map (Finset.map f)) _ _ = 1
    rw [pairMultiplicity_add, liftOld_inr_left, zero_add]
    have hf (z : Fin 3 ⊕ B) : f (e z) = Sum.inr z := by simp [f]
    rw [← hf x, ← hf y, pairMultiplicity_map]
    exact hS.2 _ _ (fun h => hxy (e.injective h))

/-- A single developed triangle retires three differences and leaves nine
hole points, giving s - 9 star colors. -/
theorem starPartition_gap_six {s : ℕ} (hs : s % 2 = 0) (hsize : 16 ≤ s) :
    NewPairPartition 1 s (s - 9) (· = .star) := by
  let q := s - 9
  have hn : 7 ≤ q := by omega
  letI : NeZero q := ⟨by omega⟩
  let D : Finset ℕ := {1, 2, 3}
  have hD : D ⊆ Finset.Icc 1 ((q - 1) / 2) := by
    intro d hd
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Finset.mem_Icc]
    omega
  refine starPartition_of_retired_classes (q := q) (by omega) hs D hD
    (by
      have hcard : D.card = 3 := by decide
      omega) (by decide) (dev013 q)
    (isTripleSystem_dev013 (by omega)) ?_
  intro x y hxy
  rw [dev013_classes hn hxy, ← sum_indicator_classes D _ hD]

private theorem development_of_three_classes {q a b c : ℕ} [NeZero q]
    (ha : 1 ≤ a ∧ a ≤ (q - 1) / 2) (hb : 1 ≤ b ∧ b ≤ (q - 1) / 2)
    (hc : 1 ≤ c ∧ c ≤ (q - 1) / 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsum : (a : ZMod q) + (b : ZMod q) = (c : ZMod q) ∨
      (a : ZMod q) + (b : ZMod q) = -(c : ZMod q)) :
    IsTripleSystem (devTriple (a : ZMod q) (b : ZMod q)) ∧
    ∀ {x y : ZMod q}, x ≠ y →
      pairMultiplicity (devTriple (a : ZMod q) (b : ZMod q)) x y =
        ∑ d ∈ ({a, b, c} : Finset ℕ), diffCount (d : ZMod q) x y := by
  have haz : (a : ZMod q) ≠ 0 := zmod_natCast_ne_zero ha.1 (by omega)
  have hbz : (b : ZMod q) ≠ 0 := zmod_natCast_ne_zero hb.1 (by omega)
  have hcz : (c : ZMod q) ≠ 0 := zmod_natCast_ne_zero hc.1 (by omega)
  have habz : (a : ZMod q) + (b : ZMod q) ≠ 0 := by
    rcases hsum with h | h <;> simp [h, hcz]
  refine ⟨isTripleSystem_devTriple haz hbz habz, ?_⟩
  intro x y hxy
  rw [pairMultiplicity_devTriple haz hbz habz hxy,
    Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simpa using hbc),
    Finset.sum_singleton, add_assoc]
  rcases hsum with h | h
  · rw [h]
  · rw [h]
    unfold diffCount
    simp only [neg_eq_iff_eq_neg, neg_sub]
    ac_rfl

private theorem starPartition_gap_twelve_of_classes {s q a b c d e f : ℕ} [NeZero q]
    (hq : q % 2 = 1) (hs : s % 2 = 0) (hsize : q + 15 = s)
    (hdiff : ∀ z ∈ ({a, b, c} ∪ {d, e, f} : Finset ℕ), 1 ≤ z ∧ z ≤ (q - 1) / 2)
    (hdistinct : [a, b, c, d, e, f].Nodup)
    (hfirst : (a : ZMod q) + (b : ZMod q) = (c : ZMod q) ∨
       (a : ZMod q) + (b : ZMod q) = -(c : ZMod q))
    (hsecond : (d : ZMod q) + (e : ZMod q) = (f : ZMod q) ∨
       (d : ZMod q) + (e : ZMod q) = -(f : ZMod q)) :
    NewPairPartition 1 s q (· = .star) := by
  let D : Finset ℕ := {a, b, c} ∪ {d, e, f}
  have hD : D ⊆ Finset.Icc 1 ((q - 1) / 2) := fun z hz => Finset.mem_Icc.mpr (hdiff z hz)
  have hcard : D.card = 6 := by
    have he : D = [a, b, c, d, e, f].toFinset := by
      ext x
      simp [D]
      tauto
    rw [he, List.toFinset_card_of_nodup hdistinct]
    rfl
  have hab : a ≠ b := by simp_all
  have hac : a ≠ c := by simp_all
  have hbc : b ≠ c := by simp_all
  have hde : d ≠ e := by simp_all
  have hdf : d ≠ f := by simp_all
  have hef : e ≠ f := by simp_all
  have hdisj : Disjoint ({a, b, c} : Finset ℕ) {d, e, f} := by
    simpa [Finset.disjoint_left] using (show
      (a ≠ d ∧ a ≠ e ∧ a ≠ f) ∧ (b ≠ d ∧ b ≠ e ∧ b ≠ f) ∧
      (c ≠ d ∧ c ≠ e ∧ c ≠ f) by simp_all)
  have hA := development_of_three_classes
    (hdiff a (by simp)) (hdiff b (by simp)) (hdiff c (by simp)) hab hac hbc hfirst
  have hB := development_of_three_classes
    (hdiff d (by simp)) (hdiff e (by simp)) (hdiff f (by simp)) hde hdf hef hsecond
  refine starPartition_of_retired_classes hq hs D hD (by omega) (by omega) _ (hA.1.add hB.1) ?_
  intro x y hxy
  rw [pairMultiplicity_add, hA.2 hxy, hB.2 hxy, Finset.sum_union hdisj]

/-- Two disjoint sets of three developed differences retire twelve color
slots from the ordinary star layer. -/
theorem starPartition_gap_twelve {s : ℕ} (hs : s % 2 = 0) (hsize : 28 ≤ s) :
    NewPairPartition 1 s (s - 15) (· = .star) := by
  set q := s - 15
  have hq : 13 ≤ q := by omega
  have hodd : q % 2 = 1 := by omega
  have hsEq : q + 15 = s := by omega
  rcases (show q = 13 ∨ q = 15 ∨ q = 17 ∨ 19 ≤ q by omega) with h13 | h15 | h17 | hb
  · rw [h13]
    apply starPartition_gap_twelve_of_classes (a := 1) (b := 3) (c := 4)
      (d := 2) (e := 5) (f := 6) (by decide) hs (by omega)
    · intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      omega
    all_goals decide +kernel
  · rw [h15]
    apply starPartition_gap_twelve_of_classes (a := 1) (b := 2) (c := 3)
      (d := 4) (e := 5) (f := 6) (by decide) hs (by omega)
    · intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      omega
    all_goals decide +kernel
  · rw [h17]
    apply starPartition_gap_twelve_of_classes (a := 1) (b := 2) (c := 3)
      (d := 4) (e := 6) (f := 7) (by decide) hs (by omega)
    · intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      omega
    all_goals decide +kernel
  · letI : NeZero q := ⟨by omega⟩
    apply starPartition_gap_twelve_of_classes (a := 1) (b := 2) (c := 3)
      (d := 4) (e := 5) (f := 9) hodd hs hsEq
    · intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      omega
    · decide
    · left
      norm_num
    · left
      norm_num

#print axioms starPartition_gap_six
#print axioms starPartition_gap_twelve

end SarvateZhang
