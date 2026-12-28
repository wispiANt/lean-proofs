module

public import Joined.Location.EndIntervalChoice
public import Joined.Location.ExtremeStepGeometry
public import Joined.Location.FirstClippingScale

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

noncomputable def locationGain {s : Sequence} (hs : s.Base) (ε : ℝ) (j : ℕ) : ℝ :=
  let S := locationHomogeneous s ε
  S.average j (locationG0 s hs ε j)-S.average j (S.test j)

noncomputable def firstClipBudget {s : Sequence} (hs : s.Base) (ε : ℝ) (j : ℕ) : ℝ :=
  locationGain hs ε j+(s.params j).locationZ

/-- The original capped gain plus the benchmark objective supplies the
growing, relatively short first clipping scale. -/
theorem location_first_clipping_scale (H : Stmt_H) {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) (K : ℕ → ℕ) (hLoc : LocationWidths s K) :
    let b := firstClipBudget hs ε
    Tendsto b atTop (𝓝 0) ∧ (∀ᶠ j in atTop, 0 < b j) ∧
      Tendsto (fun j => (b j)^(-(1/4):ℝ)) atTop atTop ∧
      Tendsto (fun j => (b j)^(-(1/4):ℝ)/((s.params j).d:ℝ)) atTop (𝓝 0) := by
  intro b
  obtain ⟨hz,hz₀⟩ := location_benchmark_scale_limit hs hCase
  have hY := location_end_gain_limit H hs hCase hf ε hε hε₁ K hLoc
  change Tendsto (locationGain hs ε) atTop (𝓝 0) at hY
  have hb : Tendsto b atTop (𝓝 0) := by
    unfold b firstClipBudget
    simpa only [add_zero] using hY.add hz
  have hY₀ : ∀ᶠ j in atTop, 0 ≤ locationGain hs ε j := by
    filter_upwards [location_end_tests_valid hs hCase hf ε hε hε₁] with j hj
    apply sub_nonneg.mpr
    unfold HomogeneousSequence.average expectation
    exact div_le_div_of_nonneg_right (sum_le_sum hj.2.2.1) (by positivity)
  have hPos : ∀ᶠ j in atTop, 0 < b j ∧ 0 < (s.params j).d := by
    filter_upwards [hz₀,hY₀,(parameter_growth hs).2.eventually_gt_atTop 0] with j hj hY' hd
    exact ⟨add_pos_of_nonneg_of_pos hY' hj,hd⟩
  have hLower : ∀ᶠ j in atTop, (1/150:ℝ) ≤ b j*√((s.params j).d:ℝ) := by
    filter_upwards [location_benchmark_scale_lower hs hCase,hY₀] with j hj hY'
    exact hj.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hY') (Real.sqrt_nonneg _))
  exact ⟨hb,hPos.mono fun _ hj => hj.1,first_clipping_scale hb hPos hLower⟩

/-- The finite cut rounding works on the concrete cell partition
at every growing relative end scale. -/
theorem location_growing_end_intervals {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop)
    (htd : Tendsto (fun j => t j/((s.params j).d:ℝ)) atTop (𝓝 0)) :
    ∃ b c : ℕ → ℕ, ∀ᶠ j in atTop, let a := s.params j
      let L := a.r*a.d
      let q := locationCellWidth a ε
      0 < b j ∧ b j < L ∧ 0 < c j ∧ c j < L ∧
      t j/2 ≤ (b j:ℝ)/a.r ∧ (b j:ℝ)/a.r ≤ 2*t j ∧
      t j/2 ≤ ((L-c j:ℕ):ℝ)/a.r ∧ ((L-c j:ℕ):ℝ)/a.r ≤ 2*t j ∧
      (∀ x y : Fin L, cellIndex q x = cellIndex q y →
        (x ∈ initialSegment L (b j) ↔ y ∈ initialSegment L (b j))) ∧
      (∀ x y : Fin L, cellIndex q x = cellIndex q y →
        (x ∈ initialSegment L (c j) ↔ y ∈ initialSegment L (c j))) := by
  apply choose_growing_end_intervals ht htd
  filter_upwards [location_end_cells_geometry hs hCase ε hε hε₁,
    hs.2.1.eventually_gt_atTop 0,(parameter_growth hs).2.eventually_gt_atTop 0] with j hj hr hd
  exact ⟨hr,hd,hj.1,hj.2.1⟩

/-- For a bounded spend per row the central likelihood error tends to zero
on a growing clipping interval. -/
theorem first_clip_likelihood_error {s c : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) (C : ℝ)
    (hc : ∀ᶠ j in atTop, 0 ≤ c j ∧ c j ≤ C) :
    ∀ᶠ j in atTop, 4*c j/(s j)^(1/3:ℝ)+8*(c j)^2/s j ≤ 1/2 := by
  have hS := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp hs
  have h₁ := hS.eventually_ge_atTop (16*C+1)
  have h₂ := hs.eventually_ge_atTop (32*C^2+1)
  filter_upwards [hc,h₁,h₂,hs.eventually_gt_atTop 0] with j hj h₁ h₂ hs₀
  have hS₀ : 0 < (s j)^(1/3:ℝ) := Real.rpow_pos_of_pos hs₀ _
  have h₁' : 16*C+1 ≤ (s j)^(1/3:ℝ) := h₁
  have h₃ : 4*c j/(s j)^(1/3:ℝ) ≤ 1/4 := by
    apply (div_le_iff₀ hS₀).2
    linarith only [hj.2,h₁']
  have h₄ : 8*(c j)^2/s j ≤ 1/4 := by
    apply (div_le_iff₀ hs₀).2
    have hSq := mul_le_mul hj.2 hj.2 hj.1 (hj.1.trans hj.2)
    nlinarith only [hSq,h₂]
  linarith only [h₃,h₄]

end Window.Location
