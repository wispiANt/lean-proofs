module

public import FracDec

public section

/-!
# Proved solution

Comparator checks that the declaration below has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The proof is
`FracDec.frac_decomposition` in `FracDec/Basic.lean`.
-/

namespace FracDec

variable {n : ℕ}

open Classical in
theorem fractional_decomposition (hn : 3 ≤ n) (adj : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ adj u u)
    (htour : ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)) :
    ∃ w : Finset (Fin n) → ℝ,
      (∀ s, 0 ≤ w s) ∧ (∀ s, s.card ≠ 3 → w s = 0) ∧
      (∀ u v, u ≠ v → ∑ s ∈ Finset.univ.filter (fun s => u ∈ s ∧ v ∈ s), w s = 1) ∧
      (n : ℝ) * (n - 3) / 6 ≤ ∑ s ∈ Finset.univ.filter (fun s => IsTT adj s), w s :=
  frac_decomposition hn adj hirr htour

end FracDec
