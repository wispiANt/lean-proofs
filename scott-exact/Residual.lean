module

public import Main
public import BaseCost

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours
open Greedy

/-- The remaining Section 5 estimate only needs the intersecting red
traces. The left side keeps both roots in each adjacent pair. -/
def ResidualBound (r : ℕ) : Prop :=
  ∃ (C : Clock r) (R : ℝ → ℝ) (z : ℕ → ℝ → ℝ),
    (∀ p ∈ Set.Ioo (0:ℝ) 1, (4*p*(1-p))^r ≤ C.τ p) ∧
    (∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ R p) ∧
    (∀ p ∈ Set.Ioo (0:ℝ) 1, p < C.h p →
      Ceiling (r-1) (p/(1-p)) (1-C.τ p) (R p/C.τ p)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Family V) (w : Finset V → ℝ),
      (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ w S) →
      1 < C.total T w ∅ 1 → ∀ π, C.Roots T w π →
      ∀ U ∈ T, ∃ G : (V → ℝ) → ℝ,
        Integrable G (iid C.distribution.measure) ∧
        (∀ σ, let L := (T.biUnion id).toList
              paddedBill C R T w π U L z σ - W r (π (forced π U L σ ∅)) ≤ G σ) ∧
        (∫ σ, G σ ∂iid C.distribution.measure) ≤
          ∑ S ∈ T with ¬ Disjoint S U, w S * (127/128)

theorem bill_of_residual {r : ℕ} (h : ResidualBound r) : BillBound r := by
  obtain ⟨C,R,z,hd,hR,hK,hres⟩ := h
  refine ⟨C,R,z,hR,hK,?_⟩
  intro V _ _ T w ht hw heavy π hπ U hu
  obtain ⟨G,hg,hc,he⟩ := hres V T w ht hw heavy π hπ U hu
  let L := (T.biUnion id).toList
  let F := fun σ => W r (π (forced π U L σ ∅))
  have hf : Integrable F (iid C.distribution.measure) :=
    integrable_outcome _ π (L.filter fun i => decide (i ∉ U)) (fun Q => W r (π Q))
  refine ⟨fun σ => G σ + F σ,hg.add hf,fun σ => sub_le_iff_le_add.mp (hc σ),?_⟩
  rw [integral_add hg hf]
  have hp := disjoint_payment hπ hw ht hd U L (fun S hS i hi =>
    mem_toList.mpr (mem_biUnion.mpr ⟨S,hS,hi⟩))
  refine (add_le_add he hp).trans (le_of_eq ?_)
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : Disjoint S U <;> norm_num [h]

end TwoColours
