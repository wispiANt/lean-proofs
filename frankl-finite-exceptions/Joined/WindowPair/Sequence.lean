module

public import Joined.WindowHomogeneous.Inputs
public import Joined.WindowPair.Absorb

@[expose] public section

/-! From the steps at each index to `WindowHomogeneous.PairGain`: (16.2) and the
absorption of `δ³𝖣₀`. -/

universe v w

namespace WindowPair

open Filter MeasureTheory ProbabilityTheory WindowHomogeneous Window.Location
open scoped Topology

/-- `𝔭 = 𝖯₁+δ³𝖣₀+τ`. -/
noncomputable def price (s : HomogeneousSequence) (δ : ℝ) (q i : ℕ) : ℝ :=
  leafProjection s (cut δ q) δ i+δ^3*leafDiscrepancy s (cut δ q) δ i+s.tau i

/-- A pair of rows at the index `i` with the steps of §17, whose trials have mean gain `G`.
The last condition is the lower bound of (16.2), `2c_σ𝖣₀ ≤ H₂+κξ`, with `2 ≤ c_σ`. -/
def PairAt (C δ κ : ℝ) (q : ℕ) (s : HomogeneousSequence) (G : ℕ → ℝ) (i : ℕ) : Prop :=
  ∃ (Ω : Type v) (U : Type w) (_ : MeasurableSpace Ω) (_ : MeasurableSpace U) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (u : Ω → U) (g : U → ℝ) (S Z Z' W : Ω → ℝ) (B H : ℝ),
    PairSteps P u g S Z Z' W B C δ (s.tau i) H (price s δ q i) ∧ G i = trialGain S u P ∧
      4*leafDiscrepancy s (cut δ q) δ i ≤ H+κ*s.xi i

theorem tau_nonneg (s : HomogeneousSequence) (i : ℕ) : 0 ≤ s.tau i := by
  unfold HomogeneousSequence.tau Window.maxAbs; positivity

theorem leafProjection_nonneg (s : HomogeneousSequence) (η δ : ℝ) (i : ℕ) :
    0 ≤ leafProjection s η δ i := by
  apply Real.sSup_nonneg
  rintro a ⟨w,-,rfl⟩
  exact sq_nonneg _

/-- Proposition 17.1 from the steps for each pair of rows. -/
theorem pairGain_of_steps {C : ℝ} (hC : 1 ≤ C) : ∃ C' δ₀ : ℝ, 0 < C' ∧ 0 < δ₀ ∧ δ₀ ≤ 1/10 ∧
    ∀ (δ : ℝ) (q : ℕ) (s : HomogeneousSequence) (G : ℕ → ℝ), 0 < δ → δ ≤ δ₀ →
      (∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop, PairAt.{v,w} C δ κ q s G i) → PairGain C' δ q s G := by
  obtain ⟨C₁,hC₁,h⟩ := pair_gain_steps.{v,w} hC
  refine ⟨C₁,min (1/10) (1/C₁),hC₁,by positivity,min_le_left _ _,?_⟩
  intro δ q s G hδ hδ₀ hs κ hκ
  filter_upwards [hs κ hκ] with i hi
  obtain ⟨Ω,U,_,_,P,_,u,g,S,Z,Z',W,B,H,hst,hG,hH⟩ := hi
  have hD : 0 ≤ leafDiscrepancy s (cut δ q) δ i := leafDiscrepancy_nonneg
  have hp := leafProjection_nonneg s (cut δ q) δ i
  have ht := tau_nonneg s i
  have h₁ := h P u g S Z Z' W B δ (s.tau i) H (price s δ q i) hδ.le ht
    (by unfold price; have : 0 ≤ δ^3*leafDiscrepancy s (cut δ q) δ i := by positivity
        linarith) hst
  rw [← hG] at h₁
  have hg : 0 ≤ G i := hG ▸ trialGain_nonneg S u P
  have h₂ : C₁*δ^3 ≤ 1 := by
    have h₃ : C₁*δ ≤ 1 := by
      have := hδ₀.trans (min_le_right _ _)
      rwa [le_div_iff₀ hC₁,mul_comm] at this
    have h₄ : δ^2 ≤ 1 := by
      have := hδ₀.trans (min_le_left _ _); nlinarith
    calc C₁*δ^3 = (C₁*δ)*δ^2 := by ring
      _ ≤ 1*1 := mul_le_mul h₃ h₄ (sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h₅ := mul_le_mul_of_nonneg_right h₂ hD
  have h₆ : 0 ≤ C₁*(leafProjection s (cut δ q) δ i+s.tau i+δ*G i) := by positivity
  unfold price at h₁
  have hx : 0 ≤ κ*s.xi i := by
    by_contra hx
    have : 0 ≤ s.xi i := by
      unfold HomogeneousSequence.xi
      have h₇ : 0 ≤ s.discrepancy i := discrepancy_nonneg
      have h₈ : 0 ≤ s.projection i := by
        apply Real.sSup_nonneg
        rintro a ⟨w,-,-,-,rfl⟩
        exact sq_nonneg _
      have := abs_nonneg (s.mu i)
      have := tau_nonneg s i
      linarith
    exact hx (mul_nonneg hκ.le this)
  linarith

end WindowPair
