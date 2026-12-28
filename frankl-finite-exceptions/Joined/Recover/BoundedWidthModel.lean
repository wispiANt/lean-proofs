module

public import Joined.Recover.BoundedWidthLower
public import Joined.Recover.BoundedWidthPricing
public import Joined.Recover.SectionPoissonTail

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Diffuse
open scoped Topology

namespace Window.Recover

noncomputable def SectionPricing.model {s : Sequence} {σ : SectionSpec s}
    (P : SectionPricing s σ) (i : ℕ) : ProbabilityMeasure ℝ :=
  poissonGaussianTest (endCellRate (s.params i).r (σ.B i)) (P.marks i) (gaussianScoreVariance (P.v i))

theorem section_mass_le_union {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (E F G : EndType (σ.B i) → Set (Vec (σ.middle i))) (h : ∀ τ, E τ ⊆ F τ ∪ G τ) :
    σ.mass i E ≤ σ.mass i F+σ.mass i G := by
  unfold SectionSpec.mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro τ _
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  exact (measureReal_mono (h τ)).trans (measureReal_union_le _ _)

theorem bounded_width_model_density (s : Sequence) {σ : SectionSpec s} (P : SectionPricing s σ)
    (hB : Tendsto σ.B atTop atTop) (hPois : σ.poissonClose)
    (hTail : ∀ᶠ i in atTop, σ.mass i (fun τ => σ.carrier i τ ∩
      {g | P.threshold i < P.score i τ g}) ≤ 1/(σ.B i : ℝ))
    (hSection : ∃ e₁ e₂ : ℕ → ℝ, Tendsto e₁ atTop (𝓝 0) ∧ Tendsto e₂ atTop (𝓝 0) ∧
        ∀ᶠ i in atTop,
          sliceFamilyMass (s.params i) (s.family i) ≤ σ.mass i (σ.carrier₀ i)+e₁ i ∧
          σ.mass i (σ.carrier₀ i) ≤ σ.mass i (σ.shiftedCarrier₀ i)+e₂ i ∧
          ∀ τ, σ.shiftedCarrier₀ i τ ⊆ σ.carrier i τ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      sliceFamilyMass (s.params i) (s.family i) ≤ ((P.model i : ProbabilityMeasure ℝ) :
        Measure ℝ).real (Set.Iic (P.threshold i))+e i := by
  obtain ⟨e₁,e₂,he₁,he₂,hE⟩ := hSection
  let d (i : ℕ) := ∑ τ, |(endTypeLaw (s.params i) (σ.B i)).real {τ}-
    (endPoissonLaw (s.params i).r (σ.B i)).real {τ}|
  let e (i : ℕ) := e₁ i+e₂ i+1/(σ.B i : ℝ)+d i
  have hInv : Tendsto (fun i => 1/(σ.B i : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hB)
  refine ⟨e,by simpa only [zero_add] using ((he₁.add he₂).add hInv).add hPois,?_⟩
  filter_upwards [hTail,hE] with i hTail hE
  let low (τ : EndType (σ.B i)) := σ.carrier i τ ∩ {g | P.score i τ g ≤ P.threshold i}
  let high (τ : EndType (σ.B i)) := σ.carrier i τ ∩ {g | P.threshold i < P.score i τ g}
  have hSplit : σ.mass i (σ.shiftedCarrier₀ i) ≤ σ.mass i low+σ.mass i high := by
    apply section_mass_le_union
    intro τ g hg
    rcases le_or_gt (P.score i τ g) (P.threshold i) with h | h
    · exact Or.inl ⟨hE.2.2 τ hg,h⟩
    · exact Or.inr ⟨hE.2.2 τ hg,h⟩
  have hLow := section_poisson_low_tail s σ i (P.marks i) (P.v i) (P.threshold i)
  change σ.mass i low ≤ (P.model i : Measure ℝ).real (Set.Iic (P.threshold i))+d i at hLow
  change σ.mass i high ≤ 1/(σ.B i : ℝ) at hTail
  dsimp only [e]
  linarith only [hE.1,hE.2.1,hSplit,hLow,hTail]

end Window.Recover
