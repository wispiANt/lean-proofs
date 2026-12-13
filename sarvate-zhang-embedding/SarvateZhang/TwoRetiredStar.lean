module

public import SarvateZhang.HoleStarLayers
public import SarvateZhang.RoundRobin

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- The row counts of one developed star family after retiring two
unsigned difference classes. -/
theorem starAllocations_two_retired {s q a b : ℕ} [NeZero q] (hq : q % 2 = 1)
    (hs : s % 2 = 0) (hs4 : 4 ≤ s) (e : ZMod q ⊕ (Fin 3 ⊕ Fin 4) ≃ Fin s)
    (ha : 1 ≤ a ∧ a ≤ (q - 1) / 2) (hb : 1 ≤ b ∧ b ≤ (q - 1) / 2) (hab : a ≠ b) :
    ∃ M : ZMod q → Alloc s, (∀ c, (M c).shape = .star ∧ (M c).Valid) ∧
      (∀ {x y : ZMod q}, x ≠ y → (∑ c, (M c).mult (e (.inl x)) (e (.inl y))) +
        diffCount (a : ZMod q) x y + diffCount (b : ZMod q) x y = 1) ∧
      (∀ (x : ZMod q) (b : Fin 3 ⊕ Fin 4), (∑ c, (M c).mult (e (.inl x)) (e (.inr b))) = 1) ∧
      (∀ (a b : Fin 3 ⊕ Fin 4), (∑ c, (M c).mult (e (.inr a)) (e (.inr b))) = 0) := by
  have hz₁ : (a : ZMod q) ≠ 0 := zmod_natCast_ne_zero ha.1 (by omega)
  have hz₂ : (b : ZMod q) ≠ 0 := zmod_natCast_ne_zero hb.1 (by omega)
  have hv₁ : (a : ZMod q).val = a := ZMod.val_natCast_of_lt (by omega)
  have hv₂ : (b : ZMod q).val = b := ZMod.val_natCast_of_lt (by omega)
  have hn₁ : (-(a : ZMod q)).val = q - a := by rw [zmod_val_neg_of_ne _ hz₁, hv₁]
  have hn₂ : (-(b : ZMod q)).val = q - b := by rw [zmod_val_neg_of_ne _ hz₂, hv₂]
  let sig : Fin 4 → ZMod q := ![(a : ZMod q), -(a : ZMod q), (b : ZMod q), -(b : ZMod q)]
  let sgn : Option (Fin 4) → ZMod q := (fun x => x.elim 0 sig)
  have hsI : Function.Injective sgn := by
    intro x y h
    have hv := congrArg ZMod.val h
    rcases x with _ | x <;> rcases y with _ | y
    · rfl
    · fin_cases y <;> simp [sgn, sig, hv₁, hv₂, hn₁, hn₂] at hv <;> omega
    · fin_cases x <;> simp [sgn, sig, hv₁, hv₂, hn₁, hn₂] at hv <;> omega
    · fin_cases x <;> fin_cases y <;> simp [sgn, sig, hv₁, hv₂, hn₁, hn₂] at hv ⊢ <;> omega
  let de := Equiv.ofBijective _ (zmod_double_bijective (n := q) (by rw [Nat.odd_iff]; exact hq))
  let off : Option (Fin 4) ↪ ZMod q := ⟨de.symm ∘ sgn, de.symm.injective.comp hsI⟩
  have hdouble (x : Option (Fin 4)) : off x + off x = sgn x := de.apply_symm_apply _
  have hzero : off none = 0 := de.injective (by
    change off none + off none = 0 + 0
    rw [hdouble]
    simp [sgn])
  have hn (x : Option (Fin 4)) : -off x ∈ Set.range off := by
    have haux : ∃ y : Option (Fin 4), sgn y = -sgn x := by
      cases x with
      | none => exact ⟨none, by simp [sgn]⟩
      | some x =>
        fin_cases x
        · exact ⟨some 1, rfl⟩
        · exact ⟨some 0, by simp [sgn, sig]⟩
        · exact ⟨some 3, rfl⟩
        · exact ⟨some 2, by simp [sgn, sig]⟩
    obtain ⟨y, hy⟩ := haux
    refine ⟨y, de.injective ?_⟩
    change off y + off y = -off x + -off x
    rw [hdouble, ← neg_add, hdouble, hy]
  obtain ⟨M, hM, hF, hH, hHH⟩ := starAllocations_of_symmetric_offsets hs4 hs e off hzero hn de.bijective
  refine ⟨M, hM, ?_, hH, hHH⟩
  intro x y hxy
  have hSum : diffCount (a : ZMod q) x y + diffCount (b : ZMod q) x y ≤ 1 := by
    let S : Finset ℕ := Finset.Icc 1 ((q - 1) / 2)
    have hsub : ({a, b} : Finset ℕ) ⊆ S := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Finset.mem_Icc.mpr ha
      · exact Finset.mem_Icc.mpr hb
    calc
      _ = ∑ d ∈ ({a, b} : Finset ℕ), diffCount (d : ZMod q) x y := by simp [hab]
      _ ≤ ∑ d ∈ S, diffCount (d : ZMod q) x y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      _ = 1 := sum_diffCount_odd hq hxy
  have hd : (fun b => off b + off b) = sgn := funext hdouble
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hrange : x - y ∈ Set.range sgn ↔
      ((a : ZMod q) = x - y ∨ (a : ZMod q) = y - x) ∨
      ((b : ZMod q) = x - y ∨ (b : ZMod q) = y - x) := by
    have he (d : ZMod q) : -d = x - y ↔ d = y - x := by rw [← neg_sub y x, neg_inj]
    constructor
    · rintro ⟨r, hr⟩
      cases r with
      | none => exact (hne hr.symm).elim
      | some r =>
        fin_cases r
        · exact Or.inl (Or.inl hr)
        · exact Or.inl (Or.inr ((he _).mp hr))
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr ((he _).mp hr))
    · rintro ((h | h) | (h | h))
      · exact ⟨some 0, h⟩
      · exact ⟨some 1, (he _).mpr h⟩
      · exact ⟨some 2, h⟩
      · exact ⟨some 3, (he _).mpr h⟩
  by_cases hcase : x - y ∈ Set.range sgn
  · have hm : (∑ c, (M c).mult (e (.inl x)) (e (.inl y))) = 0 := by
      simpa [hd, hcase] using hF hxy
    have hpos : 0 < diffCount (a : ZMod q) x y + diffCount (b : ZMod q) x y := by
      rcases hrange.mp hcase with (h | h) | (h | h) <;> simp [diffCount, h] <;> omega
    omega
  · have hm : (∑ c, (M c).mult (e (.inl x)) (e (.inl y))) = 1 := by
      simpa [hd, hcase] using hF hxy
    have ha₁ : (a : ZMod q) ≠ x - y := fun h => hcase (hrange.mpr (Or.inl (Or.inl h)))
    have ha₂ : (a : ZMod q) ≠ y - x := fun h => hcase (hrange.mpr (Or.inl (Or.inr h)))
    have hb₁ : (b : ZMod q) ≠ x - y := fun h => hcase (hrange.mpr (Or.inr (Or.inl h)))
    have hb₂ : (b : ZMod q) ≠ y - x := fun h => hcase (hrange.mpr (Or.inr (Or.inr h)))
    have ha0 : diffCount (a : ZMod q) x y = 0 := by simp [diffCount, ha₁, ha₂]
    have hb0 : diffCount (b : ZMod q) x y = 0 := by simp [diffCount, hb₁, hb₂]
    omega

#print axioms starAllocations_two_retired

end SarvateZhang
