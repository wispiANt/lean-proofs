module

public import SarvateZhang.HoleMatchingLayers
public import SarvateZhang.STS

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

private def signedSeven (q : ℕ) (j : Fin 7) : ZMod q := (j.val : ZMod q) - 3

private theorem signedSeven_injective {q : ℕ} (hq : 7 ≤ q) :
    Function.Injective (signedSeven q) := by
  intro i j h
  have he : (i.val : ZMod q) = (j.val : ZMod q) := by
    simpa [signedSeven] using congrArg (fun x : ZMod q => x + 3) h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : i.val < q),
    Nat.mod_eq_of_lt (by omega : j.val < q)] at he
  exact Fin.ext he

private theorem signedSeven_rev (q : ℕ) (j : Fin 7) :
    signedSeven q j.rev = -signedSeven q j := by
  have ha : j.rev.val + j.val = 6 := by rw [Fin.val_rev]; omega
  have hz : (j.rev.val : ZMod q) + (j.val : ZMod q) = 6 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun t : ℕ => (t : ZMod q)) ha
  unfold signedSeven
  apply eq_neg_iff_add_eq_zero.mpr
  linear_combination hz

private theorem pairMultiplicity_dev013_signed {q : ℕ} [NeZero q] (hq : 7 ≤ q)
    {x y : ZMod q} (hxy : x ≠ y) :
    pairMultiplicity (dev013 q) x y =
      if x - y ∈ Set.range (signedSeven q) then 1 else 0 := by
  classical
  have hsum : (∑ j : Fin 7, (if signedSeven q j = x - y then 1 else 0 : ℕ)) =
      if x - y ∈ Set.range (signedSeven q) then 1 else 0 := by
    split
    · rename_i h
      obtain ⟨i, hi⟩ := h
      have hiff (j : Fin 7) : signedSeven q j = x - y ↔ j = i :=
        ⟨fun he => signedSeven_injective hq (he.trans hi.symm), fun h => h.symm ▸ hi⟩
      simp [hiff]
    · rename_i h
      have hne (j : Fin 7) : signedSeven q j ≠ x - y := fun he => h ⟨j, he⟩
      simp [hne]
  rw [← hsum, pairMultiplicity_dev013 (by omega) hxy]
  have he (d : ZMod q) : (-d = x - y) ↔ d = y - x := by
    rw [← neg_sub y x, neg_inj]
  have hzero : (0 : ZMod q) ≠ x - y := fun he => hxy (sub_eq_zero.mp he.symm)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, signedSeven, Fin.val_zero,
    Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, add_zero, diffCount]
  norm_num
  simp only [he, hzero, ite_false]
  split_ifs <;> omega

/-- A round-robin layer with s - 7 matchings and triangles. The retired
differences are 1, 2 and 3, and the seven hole points carry a Steiner system. -/
theorem matchingPartition_reduced {s : ℕ} (hs : s % 2 = 0) (hs14 : 14 ≤ s) :
    NewPairPartition 1 s (s - 7) (· = .matching) := by
  classical
  let q := s - 7
  have hq : 7 ≤ q := by omega
  let : NeZero q := ⟨by omega⟩
  let d := zmod_double_bijective (n := q) (by rw [Nat.odd_iff]; omega)
  let e := Equiv.ofBijective _ d
  let offset : Fin 7 ↪ ZMod q :=
    ⟨fun j => e.symm (signedSeven q j), e.symm.injective.comp (signedSeven_injective hq)⟩
  have hdbl (j : Fin 7) : offset j + offset j = signedSeven q j :=
    e.apply_symm_apply _
  have hz : (0 : ZMod q) ∈ Set.range offset := by
    refine ⟨3, d.1 ?_⟩
    change offset 3 + offset 3 = 0 + 0
    rw [hdbl]
    simp [signedSeven]
  have hneg (j : Fin 7) : -offset j ∈ Set.range offset := by
    refine ⟨j.rev, d.1 ?_⟩
    change offset j.rev + offset j.rev = -offset j + -offset j
    rw [hdbl, signedSeven_rev, ← neg_add, hdbl]
  obtain ⟨S, hS⟩ := sts_exists (v := 7) (by decide)
  let emb : Fin 7 ↪ ZMod q ⊕ Fin 7 := Function.Embedding.inr
  let T := liftOld (W := Fin 7) (dev013 q) + S.map (Finset.map emb)
  have hr (x : ZMod q) : (Sum.inl x : ZMod q ⊕ Fin 7) ∉ Set.range emb := by
    rintro ⟨i, hi⟩
    cases hi
  have hcard : Fintype.card (ZMod q) + Fintype.card (Fin 7) = s := by
    rw [ZMod.card, Fintype.card_fin]
    omega
  have hp := newPairPartition_of_symmetric_offsets hcard hs offset hz hneg d T
    ((isTripleSystem_liftOld (isTripleSystem_dev013 (by omega))).add
      ((isTripleSystem_map _ _).mpr hS.1))
  rw [ZMod.card] at hp
  refine hp ?_ ?_ ?_
  · intro x y hxy
    change pairMultiplicity (liftOld (dev013 q) + S.map (Finset.map emb)) _ _ = _
    rw [pairMultiplicity_add, liftOld_inl, pairMultiplicity_map_of_not_mem_range emb S (hr x),
      add_zero, pairMultiplicity_dev013_signed hq hxy]
    have he : (fun b => offset b + offset b) = signedSeven q := funext hdbl
    rw [he]
  · intro x b
    change pairMultiplicity (liftOld (dev013 q) + S.map (Finset.map emb)) _ _ = _
    rw [pairMultiplicity_add, liftOld_inl_inr, pairMultiplicity_map_of_not_mem_range emb S (hr x)]
  · intro x y hxy
    change pairMultiplicity (liftOld (dev013 q) + S.map (Finset.map emb)) (emb x) (emb y) = 1
    rw [pairMultiplicity_add, show emb x = Sum.inr x from rfl,
      liftOld_inr_left, zero_add]
    change pairMultiplicity (S.map (Finset.map emb)) (emb x) (emb y) = 1
    rw [pairMultiplicity_map]
    exact hS.2 x y hxy

#print axioms matchingPartition_reduced

end SarvateZhang
