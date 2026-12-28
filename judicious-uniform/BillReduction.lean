module

public import TiltedBill

@[expose] public section

open MeasureTheory Finset TwoColours TwoColours.Greedy
noncomputable section
namespace AllColours

def multiplier (r : ℕ) (b : ℝ) (H : ℝ → ℝ) (p : ℝ) := H p / (2^r*b^r)

def BillBound (r : ℕ) (a b : ℝ) : Prop :=
  ∃ (C : Clock r) (H R : ℝ → ℝ) (z : ℕ → ℝ → ℝ),
    (∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ H p ∧ a/b-(a/b-1)*y C a p ≤ H p ∧ 0 ≤ R p ∧
      (p < C.h p → Ceiling (r-1) (p/(1-p)) (1-C.τ p) (R p / C.τ p))) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Family V) (W : Finset V → ℝ),
      (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ W S) →
      (∑ S ∈ T, W S = 1/(2^r*a^r)) →
      1 < C.total T W ∅ 1 → ∀ π, C.Roots T W π → ∀ U ∈ T,
      ∃ G : (V → ℝ) → ℝ, Integrable G (iid C.distribution.measure) ∧
        (∀ σ, paddedTilt C R (multiplier r b H) T W π U (T.biUnion id).toList z σ ≤ G σ) ∧
        (∫ σ, G σ ∂iid C.distribution.measure) ≤ 1

theorem clock_of_bill {r : ℕ} {a b : ℝ} (hb : 0 < b) (bound : BillBound r a b) :
    ClockBound r a b := by
  obtain ⟨C,H,R,z,hp,law⟩ := bound
  refine ⟨C,H,R,hp,?_⟩
  intro V _ _ T W ht hw total large π roots U hu
  obtain ⟨G,hG,hb',hcost⟩ := law V T W ht hw total large π roots U hu
  let L := (T.biUnion id).toList
  let μ := C.distribution.measure
  let F := multiplier r b H
  have cover (i : V) (hi : i ∈ U) : i ∈ L :=
    mem_toList.mpr (mem_biUnion.mpr ⟨U,hu,hi⟩)
  have eq (Q : Finset V) :
      H (π Q) * unitBlue C R b T W π Q U = F (π Q) * unitCost C R T W π U Q := by
    unfold unitBlue unitCost F multiplier term scale
    dsimp only
    ring
  have hf := integrable_outcome μ π L (fun Q => F (π Q) * unitCost C R T W π U Q)
  have hi := ((resample_preserving μ U).integrable_comp hf.aestronglyMeasurable).mpr hf
  dsimp only
  simp_rw [eq]
  rw [resample_integral μ U _ hf]
  refine (integral_mono hi.integral_prod_left hG ?_).trans hcost
  intro σ
  have hn : ∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ F p :=
    fun p h => div_nonneg (hp p h).1 (by positivity)
  exact (tilted_bound hn hw ht roots (fun p h => (hp p h).2.2.1) hu L cover σ z).trans (hb' σ)

theorem of_bills
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (unequal : ∀ r : ℕ, 4 ≤ r → ∀ a b : ℝ, 0 < a → 0 < b → a+b = 1 →
      4/3 ≤ a/b → a/b ≤ 2 → BillBound r a b) : Statement :=
  of_clocks equal fun r hr a b ha hb hs hl hu =>
    clock_of_bill hb (unequal r hr a b ha hb hs hl hu)

end AllColours
