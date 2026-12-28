module

public import Bill

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours
open Greedy

/-- The remaining analytic problem. For every root system, each single
blue trace has an integrable majorant for its padded Section 5 charges.
The cutoff argument z gives survival probabilities at the cutoffs. -/
def BillBound (r : ℕ) : Prop :=
  ∃ (C : Clock r) (R : ℝ → ℝ) (z : ℕ → ℝ → ℝ),
    (∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ R p) ∧
    (∀ p ∈ Set.Ioo (0:ℝ) 1, p < C.h p →
      Ceiling (r-1) (p/(1-p)) (1-C.τ p) (R p/C.τ p)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Family V) (w : Finset V → ℝ),
      (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ w S) →
      1 < C.total T w ∅ 1 → ∀ π, C.Roots T w π →
      ∀ U ∈ T, ∃ G : (V → ℝ) → ℝ,
        Integrable G (iid C.distribution.measure) ∧
        (∀ σ, paddedBill C R T w π U (T.biUnion id).toList z σ ≤ G σ) ∧
        (∫ σ, G σ ∂iid C.distribution.measure) ≤
          ∑ S ∈ T, w S * (1 - (if Disjoint S U then 0 else 1) / 128)

theorem joint_of_bill {r : ℕ} (h : BillBound r) : JointBound r := by
  obtain ⟨C,R,z,hR,hK,hbill⟩ := h
  refine ⟨C,R,hR,hK,?_⟩
  intro V _ _ T w b ht hw hb he π hπ
  apply mean_of_single hb
  intro U hu
  obtain ⟨G,hG,hb',hcost⟩ := hbill V T w ht hw he π hπ U hu
  let L := (T.biUnion id).toList
  let μ := C.distribution.measure
  have cover (i : V) (hi : i ∈ U) : i ∈ L :=
    mem_toList.mpr (mem_biUnion.mpr ⟨U,hu,hi⟩)
  have hf := integrable_outcome μ π L (unitCost C R T w π U)
  have hi := ((resample_preserving μ U).integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [resample_integral μ U _ hf]
  refine (integral_mono hi.integral_prod_left hG ?_).trans hcost
  intro σ
  exact (padded_bound hw ht hπ hR hu L cover σ z).trans (hb' σ)

end TwoColours
