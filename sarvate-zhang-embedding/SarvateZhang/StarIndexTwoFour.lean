module

public import SarvateZhang.TwoRetiredStar
public import SarvateZhang.ShortTriangleOrbit
public import SarvateZhang.STS

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- An index-two layer with halved deficit four. The two star families
retire disjoint pairs of cyclic differences, covered by one short orbit
and one developed triangle. -/
theorem starPartition_indexTwo_four {s : ℕ} (hs : s % 6 = 4) (hs28 : 28 ≤ s) :
    NewPairPartition 2 s (2 * (s - 7)) (· = .star) := by
  let d := (s - 7) / 3
  let q := 3 * d
  have hq : q = s - 7 := by omega
  have hd : 7 ≤ d := by omega
  have hodd : q % 2 = 1 := by omega
  have heven : s % 2 = 0 := by omega
  letI : NeZero q := ⟨by omega⟩
  let V := ZMod q ⊕ (Fin 3 ⊕ Fin 4)
  let e : V ≃ Fin s := Fintype.equivOfCardEq (by
    change Fintype.card (ZMod q ⊕ (Fin 3 ⊕ Fin 4)) = Fintype.card (Fin s)
    simp only [Fintype.card_sum, ZMod.card, Fintype.card_fin]
    omega)
  obtain ⟨A, hA, hAfinite, hAmix, hAhole⟩ := starAllocations_two_retired
    (a := d) (b := 1) hodd heven (by omega) e (by omega) (by omega) (by omega)
  obtain ⟨B, hB, hBfinite, hBmix, hBhole⟩ := starAllocations_two_retired
    (a := 2) (b := 3) hodd heven (by omega) e (by omega) (by omega) (by omega)
  obtain ⟨R, hR, hcR⟩ := exists_shortTriangleOrbit d (by omega)
  let U := R + dev013 q
  have hU : IsTripleSystem U := hR.add (isTripleSystem_dev013 (by omega))
  have hUcount {x y : ZMod q} (hxy : x ≠ y) :
      pairMultiplicity U x y =
        diffCount (d : ZMod q) x y + diffCount (1 : ZMod q) x y +
          diffCount (2 : ZMod q) x y + diffCount (3 : ZMod q) x y := by
    rw [show U = R + dev013 q from rfl, pairMultiplicity_add, hcR x y hxy,
      pairMultiplicity_dev013 (by omega) hxy]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    omega
  obtain ⟨P, hP⟩ := sts_exists (v := 7) (by decide)
  let p : (Fin 3 ⊕ Fin 4) ≃ Fin 7 := finSumFinEquiv
  let f : Fin 7 ↪ V := p.symm.toEmbedding.trans Function.Embedding.inr
  let H : Blocks V := (2 • P).map (Finset.map f)
  let T : Blocks V := liftOld U + H
  have hT : IsTripleSystem T := (isTripleSystem_liftOld hU).add
    ((isTripleSystem_map _ _).mpr (hP.1.nsmul 2))
  have hnot (x : ZMod q) : (Sum.inl x : V) ∉ Set.range f := by
    rintro ⟨i, hi⟩
    cases hi
  have hff {x y : ZMod q} (hxy : x ≠ y) :
      pairMultiplicity T (.inl x) (.inl y) = pairMultiplicity U x y := by
    rw [show T = liftOld U + H from rfl, pairMultiplicity_add, liftOld_inl,
      show H = _ from rfl, pairMultiplicity_map_of_not_mem_range f _ (hnot x), add_zero]
  have hfh (x : ZMod q) (y : Fin 3 ⊕ Fin 4) : pairMultiplicity T (.inl x) (.inr y) = 0 := by
    rw [show T = liftOld U + H from rfl, pairMultiplicity_add, liftOld_inl_inr,
      show H = _ from rfl, pairMultiplicity_map_of_not_mem_range f _ (hnot x)]
  have hhh {x y : Fin 3 ⊕ Fin 4} (hxy : x ≠ y) : pairMultiplicity T (.inr x) (.inr y) = 2 := by
    rw [show T = liftOld U + H from rfl, pairMultiplicity_add, liftOld_inr_left, zero_add]
    have hf (a : Fin 3 ⊕ Fin 4) : f (p a) = Sum.inr a := by
      simp [f]
      rfl
    rw [← hf x, ← hf y, show H = _ from rfl, pairMultiplicity_map, pairMultiplicity_nsmul,
      hP.2 _ _ (fun h => hxy (p.injective h))]
  let X : Multiset (Alloc s) := (Finset.univ : Finset (ZMod q)).val.map A
  let Y : Multiset (Alloc s) := (Finset.univ : Finset (ZMod q)).val.map B
  refine ⟨X + Y, T.map (Finset.map e.toEmbedding), ?_, ?_, ?_, (isTripleSystem_map _ _).mpr hT, ?_⟩
  · simp [X, Y, ZMod.card, hq, two_mul]
  · intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
      exact (hA i).1
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
      exact (hB i).1
  · intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
      exact (hA i).2
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
      exact (hB i).2
  · intro x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    have hne : x ≠ y := fun h => hxy (congrArg e h)
    simp only [X, Y, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def]
    change ((∑ c, (A c).mult (e x) (e y)) + (∑ c, (B c).mult (e x) (e y))) +
      pairMultiplicity (T.map (Finset.map e.toEmbedding)) (e.toEmbedding x) (e.toEmbedding y) = 2
    rw [pairMultiplicity_map]
    rcases x with x | x <;> rcases y with y | y
    · have hxy' : x ≠ y := fun h => hne (congrArg Sum.inl h)
      rw [hff hxy', hUcount hxy']
      have ha := hAfinite hxy'
      have hb := hBfinite hxy'
      simp only [Nat.cast_one, Nat.cast_ofNat] at ha hb
      omega
    · rw [hAmix, hBmix, hfh]
    · simp only [Alloc.mult_comm _ (e (.inr x)), pairMultiplicity_comm T (Sum.inr x), hAmix, hBmix, hfh]
    · rw [hAhole, hBhole, hhh (fun h => hne (congrArg Sum.inr h))]

#print axioms starPartition_indexTwo_four

end SarvateZhang
