module

public import SarvateZhang.Graph
public import SarvateZhang.GlueAlloc

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

section

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

private def factorBlock (u : W) (f : Equiv.Perm V) (x : V) : Finset (V ⊕ W) :=
  {.inl x, .inl (f x), .inr u}

private def factorCopy (u : W) (f : Equiv.Perm V) : Blocks (V ⊕ W) :=
  (Finset.univ : Finset V).val.map (factorBlock u f)

private theorem factorCopy_isTripleSystem (u : W) (f : Equiv.Perm V) (hf : ∀ x, f x ≠ x) :
    IsTripleSystem (factorCopy u f) := by
  apply isTripleSystem_iff_mem.mpr
  intro T hT
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hT
  rw [factorBlock, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp
  · simp [Ne.symm (hf x)]

private theorem factorCopy_count (u : W) (f : Equiv.Perm V) (x y : V ⊕ W) :
    pairMultiplicity (factorCopy u f) x y =
      ∑ z : V, (if x ∈ factorBlock u f z ∧ y ∈ factorBlock u f z then 1 else 0) := by
  unfold pairMultiplicity factorCopy
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val, Finset.card_filter]
  rfl

private theorem factorCopy_old (u : W) (f : Equiv.Perm V) {x y : V} (hxy : x ≠ y) :
    pairMultiplicity (factorCopy u f) (.inl x) (.inl y) =
      (if f x = y then 1 else 0) + (if f y = x then 1 else 0) := by
  rw [factorCopy_count]
  have he (z : V) : (if z = x ∧ f x = y then 1 else 0) + (if z = y ∧ f y = x then 1 else 0) =
      (if (x = z ∨ x = f z) ∧ (y = z ∨ y = f z) then 1 else 0) := by
    by_cases hzx : z = x
    · subst z
      simp [hxy, eq_comm]
    · by_cases hzy : z = y
      · subst z
        simp [hxy, eq_comm]
      · have hh : ¬ (x = f z ∧ y = f z) := fun h => hxy (h.1.trans h.2.symm)
        simp [hzx, hzy, Ne.symm hzx, Ne.symm hzy, hh]
  simp only [factorBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
    Sum.inl_ne_inr, or_false]
  rw [← Finset.sum_congr rfl (fun z _ => he z), Finset.sum_add_distrib]
  simp [ite_and]

private theorem factorCopy_mixed (u w : W) (f : Equiv.Perm V) (hf : ∀ x, f x ≠ x) (x : V) :
    pairMultiplicity (factorCopy u f) (.inl x) (.inr w) = if w = u then 2 else 0 := by
  rw [factorCopy_count]
  by_cases h : w = u
  · subst w
    have he (z : V) : (if x = z ∨ x = f z then 1 else 0) =
        (if x = z then 1 else 0) + (if x = f z then 1 else 0) := by
      by_cases hz : x = z
      · subst z
        simp [Ne.symm (hf x)]
      · simp [hz]
    simp only [factorBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, or_false, false_or, and_true, ite_true]
    rw [Finset.sum_congr rfl (fun z _ => he z), Finset.sum_add_distrib, ← Equiv.sum_comp f.symm
      (fun z => if x = f z then (1 : ℕ) else 0)]
    simp [eq_comm]
  · simp [factorBlock, h]

private theorem factorCopy_new (u : W) (f : Equiv.Perm V) {x y : W} (hxy : x ≠ y) :
    pairMultiplicity (factorCopy u f) (.inr x) (.inr y) = 0 := by
  rw [factorCopy_count]
  simp [factorBlock, show ¬ (x = u ∧ y = u) from fun h => hxy (h.1.trans h.2.symm)]

end

/-- A 2s-regular old-pair residual supplies exactly two more incidences
between each old point and each new point. -/
theorem exists_localFill_of_regularResidual {n s k : ℕ} (hk : 2 ≤ k)
    (D : Blocks (Fin n ⊕ Fin s)) (hD : IsTripleSystem D)
    (G : Fin n → Fin n → ℕ) (hG : MG.IsMultigraph G) (hdeg : ∀ x, MG.deg G x = 2 * s)
    (quota : Fin s → Fin s → ℕ)
    (hold : ∀ {x y : Fin n}, x ≠ y → pairMultiplicity D (.inl x) (.inl y) + G x y = k)
    (hmix : ∀ (x : Fin n) (y : Fin s), pairMultiplicity D (.inl x) (.inr y) = k - 2)
    (hnew : ∀ {x y : Fin s}, x ≠ y → pairMultiplicity D (.inr x) (.inr y) = quota x y) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill k quota B := by
  obtain ⟨f, hfix, hf⟩ := MG.petersen_perm s G hG hdeg
  let C (i : Fin s) := factorCopy i (f i)
  let B := ∑ i, C i
  have hB : IsTripleSystem B :=
    isTripleSystem_sum _ C fun i _ => factorCopy_isTripleSystem i (f i) (hfix i)
  have hsum (a b : Fin n ⊕ Fin s) :
      pairMultiplicity B a b = ∑ i, pairMultiplicity (C i) a b := by
    change pairMultiplicity (∑ i ∈ (Finset.univ : Finset (Fin s)), C i) a b = _
    exact pairMultiplicity_sum ..
  have hMix (x : Fin n) (y : Fin s) : pairMultiplicity (D + B) (.inl x) (.inr y) = k := by
    rw [pairMultiplicity_add, hmix, hsum]
    simp only [C, factorCopy_mixed _ _ _ (hfix _)]
    have hh : (∑ i : Fin s, (if y = i then 2 else 0 : ℕ)) = 2 := by simp
    omega
  refine ⟨D + B, hD.add hB, ?_⟩
  intro x y hxy
  rcases x with x | x <;> rcases y with y | y
  · have hn : x ≠ y := fun h => hxy (congrArg Sum.inl h)
    rw [pairMultiplicity_add, hsum]
    simp only [C, factorCopy_old _ _ hn]
    rw [← hf]
    exact hold hn
  · exact hMix x y
  · rw [pairMultiplicity_comm]
    exact hMix y x
  · have hn : x ≠ y := fun h => hxy (congrArg Sum.inr h)
    rw [pairMultiplicity_add, hsum, hnew hn]
    simp [C, factorCopy_new _ _ hn]
    rfl

#print axioms exists_localFill_of_regularResidual

end SarvateZhang
