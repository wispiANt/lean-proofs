module

public import SarvateZhang.Counting

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

/-- Every size within the total capacity can be distributed over finitely
many entries without exceeding any individual capacity. -/
theorem exists_capped_weights {C : Type*} [Fintype C] (cap : C → ℕ) {p : ℕ}
    (hp : p ≤ ∑ c, cap c) :
    ∃ w : C → ℕ, (∀ c, w c ≤ cap c) ∧ ∑ c, w c = p := by
  classical
  induction p with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | succ p ih =>
    obtain ⟨w, hw, hsum⟩ := ih (by omega)
    have hfree : ∃ c, w c < cap c := by
      by_contra! h
      have hc (c : C) : w c = cap c := Nat.le_antisymm (hw c) (h c)
      simp only [hc] at hsum
      omega
    obtain ⟨a, ha⟩ := hfree
    refine ⟨fun c => w c + (if c = a then 1 else 0), ?_, ?_⟩
    · intro c
      by_cases h : c = a
      · subst c
        simpa using ha
      · simp [h, hw]
    · simp [Finset.sum_add_distrib, hsum]

#print axioms exists_capped_weights

end SarvateZhang
