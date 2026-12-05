module

public import FracTT3

public section

/-!
# Proved solution

Comparator checks that the declarations below have exactly the statements of their
counterparts in `Challenge.lean` and use only the permitted axioms. The proof is
`FracTT3.frac_packing_ceil` in `FracTT3/Basic.lean`.
-/

namespace FracTT3

variable {n : ℕ}

theorem fractional_tt3_packing (adj : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ adj u u)
    (htour : ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)) :
    ∃ phi : Fin n × Fin n × Fin n → ℝ,
      (∀ t, 0 ≤ phi t) ∧ (∀ t, ¬ TT adj t → phi t = 0) ∧
      (∀ u v, adj u v → ∑ t, phi t * arcInd t (u, v) ≤ 1) ∧
      ((⌈(n : ℝ) * (n - 3) / 6⌉ : ℤ) : ℝ) ≤ ∑ t, phi t :=
  frac_packing_ceil adj hirr htour

end FracTT3
