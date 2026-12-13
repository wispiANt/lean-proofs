module

public import SarvateZhang.EmptyLayer

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- Place prescribed numbers of copies of each class through the new
vertices with arbitrary vertex demands of the same total size. -/
theorem exists_copyDistribution {W : Type*} [Fintype W] [DecidableEq W]
    (T : ℕ) (g : ℕ → ℕ) (need : W → ℕ)
    (hsum : ∑ d ∈ Finset.Icc 1 T, g d = ∑ y, need y) :
    ∃ c : (Σ y, Fin (need y)) → ℕ, (∀ i, c i ∈ Finset.Icc 1 T) ∧
      ∀ d ∈ Finset.Icc 1 T, (Finset.univ.filter fun i => c i = d).card = g d := by
  let I := Σ y, Fin (need y)
  have hcard : ∑ y, need y = Fintype.card I := by
    simp [I, Fintype.card_sigma]
  obtain ⟨c, hm, hf⟩ := exists_copyAssign T (Fintype.card I) 1 g (by simpa [hcard] using hsum)
  let e : I ≃ (Fin (Fintype.card I) × Fin 1) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod])
  refine ⟨c ∘ e, fun i => hm (e i), fun d hd => ?_⟩
  rw [← hf d hd]
  refine Finset.card_nbij' e e.symm ?_ ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro x hx
    simpa using hx
  · intro x _
    simp
  · intro x _
    simp

theorem card_sigma_fst_fiber {W : Type*} [Fintype W] [DecidableEq W]
    (need : W → ℕ) (y : W) :
    (Finset.univ.filter fun i : Σ y, Fin (need y) => i.1 = y).card = need y := by
  classical
  rw [← Fintype.card_fin (need y), ← Finset.card_univ]
  refine Finset.card_bij' (fun i hi => (Finset.mem_filter.mp hi).2 ▸ i.2)
    (fun a _ => ⟨y, a⟩) ?_ ?_ ?_ ?_
  · simp
  · simp
  · rintro ⟨z, a⟩ ha
    have hzy : z = y := (Finset.mem_filter.mp ha).2
    subst z
    rfl
  · simp

#print axioms exists_copyDistribution
#print axioms card_sigma_fst_fiber

end SarvateZhang
