module

public import Inducibility

@[expose] public section
noncomputable section
namespace Inducibility
open Filter Topology Finset
open scoped Classical

/-- Balogh, Lidický and Luo, Conjecture 8, with strict non-global peaks. -/
theorem many_peaks (k : ℕ) (hk : 0 < k) :
    ∃ t : ℕ, 3 ≤ t ∧ ∃ x : Fin k → ℝ, Function.Injective x ∧
      ∀ i, peak (profile t) (x i) := by
  obtain ⟨t,⟨x,_,h⟩,ht⟩ := ((consecutive k).and (eventually_ge_atTop (k+2))).exists
  refine ⟨t,by omega,_,?_,h⟩
  intro i j hij
  simp only [one_div, sub_right_inj, inv_inj, add_left_inj, Nat.cast_inj, Nat.add_left_cancel_iff] at hij
  exact Fin.ext hij

end Inducibility
