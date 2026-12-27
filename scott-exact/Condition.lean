module

public import Law
public import Probability

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours.Clock
open Greedy
variable {r : ℕ} {C : Clock r} {V : Type} [DecidableEq V] [Fintype V]
    {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}

/-- Necessary product bound with a fixed external order. The acceptance
factor is closed at p. No clock atom is lost because λ is positive. -/
theorem Roots.condition (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    (U J : Finset V) (σ : V → ℝ) (L : List V) (ho : Ordered σ L) (E : Set (V → ℝ))
    (he : ∀ t ∈ E, ∃ (τ : V → ℝ) (l : List V),
      (∀ a ∈ U, τ a = t a) ∧ (∀ a ∈ L, τ a = σ a) ∧
      Ordered τ l ∧ (∀ i ∈ U, i ∈ l) ∧ l.filter (fun i => decide (i ∉ U)) = L ∧
      run π τ ∅ l ∩ U = J) :
    (iid C.distribution.measure E).toReal ≤ C.h (π (run π σ J L)) ^ J.card *
      ∏ i ∈ U \ J, (1-C.h (threshold π σ i J L)) := by
  have ha := hπ.anti hw
  have hp := (hπ (run π σ J L)).1
  have h := conditional_probability C.distribution.measure ha U J σ L E he
  rw [C.cdf (Set.Ioo_subset_Icc_self hp)] at h
  refine h.trans (le_of_eq (congrArg (_ * ·) (prod_congr rfl ?_)))
  intro i _
  exact C.survival ⟨threshold_pos (fun P => (hπ P).1.1) _ _ _,
    (threshold_le_root ha ho i J).trans_lt hp.2⟩

end TwoColours.Clock
