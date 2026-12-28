module

public import Joined.Short.JoinSummary
public import Joined.Short.TheoremX1

@[expose] public section

/-! Theorem X1 from the estimates of §§26 and 27 on one clip. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowShort

/-- `S H → 0` gives `S = o(P)`. -/
theorem scale_of_slope {s : Sequence} {K : ℕ → ℕ} {c₁ : ℝ} {S : ℕ → ℝ} (hs : s.Base)
    (hP : PureWidths s K) (hA : AssumptionA s K c₁) (hS : ∀ i, 1 ≤ S i)
    (hSH : Tendsto (fun i => S i * (Split.pure (s.params i) (K i)).H) atTop (𝓝 0)) :
    LittleO S fun i => (Split.pure (s.params i) (K i)).P := by
  intro ε hε
  filter_upwards [hSH.eventually (gt_mem_nhds hε), (central_scale hs hP hA).2] with i h hSc
  let b := Split.pure (s.params i) (K i)
  have hP₀ : 0 < b.P := hSc.2.2.1
  have hl : 0 ≤ b.ell := hSc.2.1
  have hS₀ : 0 < S i := lt_of_lt_of_le one_pos (hS i)
  change S i * b.H < ε at h
  have h₁ : S i * (1 / b.P) ≤ S i * b.H :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hl) hS₀.le
  change |S i| ≤ ε * |b.P|
  rw [abs_of_pos hS₀, abs_of_pos hP₀]
  rw [mul_one_div] at h₁
  exact ((div_lt_iff₀ hP₀).mp (h₁.trans_lt h)).le

/-- The estimates of §§26 and 27 in the setting of X1. -/
def Estimates_27 (c₁ δ₀ : ℝ) : Prop :=
  ∀ (s : Sequence) (K₀ K : ℕ → ℕ), s.Base → s.Maximum → PureWidths s K₀ → RelClose s K₀ →
    AssumptionA s K₀ c₁ →
    let b i := Split.pure (s.params i) (K₀ i)
    let short := ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      ShortWidth s δ₀ K₀ i ≤ (K₀ i : ℝ) ^ (1 / (1 + 1) - ρ)
    ((∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ (b i).ell * (b i).P) ∨ short) →
    (¬ Tendsto (fun i => (b i).α / (b i).β) atTop (𝓝 1) → short) →
    PureWidths s K → RelClose s K → AssumptionA s K (c₁ / 4) →
    Tendsto (fun i => (K i : ℝ) / (K₀ i : ℝ)) atTop (𝓝 1) →
    LittleO (fun i => (K i : ℝ) - K₀ i)
      (fun i => ((Split.pure (s.params i) (K₀ i)).H ^ 2)⁻¹) →
    (∀ᶠ i in atTop, ShortWidth s δ₀ K i ≤ ShortWidth s δ₀ K₀ i) →
    MinimalWidth s δ₀ K →
    ∃ (M L : ℕ → ℕ) (μ : ℕ → ℝ) (c : (i : ℕ) → Fin (s.params i).n → ℝ),
      ClipEstimates s K (ShortWidth s δ₀ K) M L μ c

theorem summary_of_estimates {c₁ δ₀ : ℝ} (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (h : Estimates_27 c₁ δ₀) : Summary_27_2 c₁ δ₀ := by
  intro s K₀ K hs hmax hP₀ hClose₀ hA₀ b short hcase hslope hP hClose hratio hdiff hle hMin
  have hA : AssumptionA s K (c₁ / 4) := by
    refine width_move_assumption hc₁ hs hP₀ hP hA₀ fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hratio ε hε, hA₀.1.eventually_ge_atTop 1] with i h h₁
    have hK : (0 : ℝ) < K₀ i := by exact_mod_cast h₁
    rw [Real.dist_eq, div_sub_one hK.ne', abs_div, div_lt_iff₀ (abs_pos.mpr hK.ne')] at h
    exact h.le
  have hc₁' : 0 < c₁ / 4 := by positivity
  have hSH := short_width_scale_small hs hP hc₁' hδ.1 hA rank_ratios hClose
  have hS (i : ℕ) : 1 ≤ ShortWidth s δ₀ K i := by
    have := (transition_spec (Split.pure (s.params i) (K i)) (s.family i) hδ.1.le).1
    unfold ShortWidth
    exact_mod_cast this
  obtain ⟨M, L, μ, c, hE⟩ := h s K₀ K hs hmax hP₀ hClose₀ hA₀ hcase hslope hP hClose hA hratio
    hdiff hle hMin
  exact ⟨M, L, μ, c, hE.summary hs hc₁' hP hA hS hSH (scale_of_slope hs hP hA hS hSH)⟩

/-- **Theorem X1** from the estimates of §§26 and 27 on one clip. -/
theorem theorem_X1_of_estimates {c₁ δ₀ : ℝ} (hc₁ : 0 < c₁) (hδ : δ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (h : Estimates_27 c₁ δ₀) : TheoremX1 c₁ δ₀ :=
  theorem_X1_of_summary hc₁ hδ (summary_of_estimates hc₁ hδ h)

end WindowShort
