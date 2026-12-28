module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Joined.PriceNoiseDensity

@[expose] public section

/-! One-sided first derivative test, second derivative test at a maximum, and
existence of a maximum on a closed set with a bounded superlevel set. -/

open Set Filter Topology

open Diffuse.PriceNoise

namespace HalfBound

lemma deriv_nonneg_of_left_max {g : ℝ → ℝ} {g' a s : ℝ} (h : HasDerivAt g g' s) (ha : a < s)
    (hm : ∀ u ∈ Ioo a s, g u ≤ g s) : 0 ≤ g' := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono s (fun u (hu : u ∈ Iio s) ↦ (ne_of_lt hu)))
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with u hu
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [hm u hu]) (by linarith [hu.2])

lemma deriv_nonpos_of_right_max {g : ℝ → ℝ} {g' b s : ℝ} (h : HasDerivAt g g' s) (hb : s < b)
    (hm : ∀ u ∈ Ioo s b, g u ≤ g s) : g' ≤ 0 := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono s (fun u (hu : u ∈ Ioi s) ↦ (ne_of_gt hu)))
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with u hu
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [hm u hu]) (by linarith [hu.1])

/-- Second derivative test at a global maximum of a function on a line. -/
lemma second_deriv_nonpos {g g' : ℝ → ℝ} {g2 : ℝ} (h : ∀ t, HasDerivAt g (g' t) t)
    (h2 : HasDerivAt g' g2 0) (hm : ∀ t, g t ≤ g 0) : g2 ≤ 0 := by
  by_contra hc
  push Not at hc
  have hd : deriv g = g' := funext fun t ↦ (h t).deriv
  have h0 : g' 0 = 0 := by
    have : IsLocalMax g 0 := Eventually.of_forall hm
    exact this.hasDerivAt_eq_zero (h 0)
  have hmin := isLocalMin_of_deriv_deriv_pos (f := g) (x₀ := 0) (by rw [hd, h2.deriv]; exact hc)
    (by rw [hd, h0]) (h 0).continuousAt
  have he : g =ᶠ[𝓝 0] fun _ ↦ g 0 := by
    filter_upwards [hmin] with t ht using le_antisymm (hm t) ht
  have he' : g' =ᶠ[𝓝 0] fun _ ↦ 0 := by
    have := he.deriv
    rw [hd] at this
    simpa using this
  have := h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he')
  linarith

lemma exists_max_of_bounded {F : Type*} [NormedAddCommGroup F] [ProperSpace F]
    {S : Set F} (hS : IsClosed S) {D : F → ℝ} (hD : ContinuousOn D S) {p₀ : F} (h0 : p₀ ∈ S)
    {R : ℝ} (hR : ∀ p ∈ S, D p₀ ≤ D p → ‖p‖ ≤ R) : ∃ p ∈ S, ∀ q ∈ S, D q ≤ D p := by
  have hc : IsCompact (S ∩ Metric.closedBall 0 R) :=
    (isCompact_closedBall (0 : F) R).inter_left hS
  have h0' : p₀ ∈ S ∩ Metric.closedBall 0 R := ⟨h0, by simpa using hR p₀ h0 le_rfl⟩
  obtain ⟨p, hp, hm⟩ := hc.exists_isMaxOn ⟨p₀, h0'⟩ (hD.mono inter_subset_left)
  refine ⟨p, hp.1, fun q hq ↦ ?_⟩
  by_cases h : D p₀ ≤ D q
  · exact hm ⟨hq, by simpa using hR q hq h⟩
  · exact (not_le.1 h).le.trans (hm h0')

end HalfBound
