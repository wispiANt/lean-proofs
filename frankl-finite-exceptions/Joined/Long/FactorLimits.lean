module

public import Joined.Long.FactorNoise
public import Joined.RoundingDyadicLimit

@[expose] public section

/-! The budgets of `FactorTraversal` and `FactorNoise` tend to zero when `R = o(P)`. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowLong

/-- The rates used in the limit. -/
structure Rates (S R K : ℕ → ℝ) : Prop where
  K_top : Tendsto K atTop atTop
  one_le : ∀ᶠ i in atTop, 1 ≤ S i ∧ S i ≤ R i
  small : Tendsto (fun i => R i / Real.sqrt (K i)) atTop (𝓝 0)
  ratio : Tendsto (fun i => S i / R i) atTop (𝓝 0)

namespace Rates
variable {S R K : ℕ → ℝ} (h : Rates S R K)
include h

theorem square : Tendsto (fun i => (R i)^2 / K i) atTop (𝓝 0) := by
  have h1 := h.small.pow 2
  rw [zero_pow two_ne_zero] at h1
  refine h1.congr' ?_
  filter_upwards [h.K_top.eventually_ge_atTop 0] with i hi
  rw [div_pow, Real.sq_sqrt hi]

theorem scale : Tendsto (fun i => S i / K i) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ h.square
  · filter_upwards [h.K_top.eventually_ge_atTop 0, h.one_le] with i hi h1
    exact div_nonneg (by linarith [h1.1]) hi
  · filter_upwards [h.K_top.eventually_ge_atTop 0, h.one_le] with i hi h1
    exact div_le_div_of_nonneg_right (by nlinarith [h1.1, h1.2]) hi

theorem mixed : Tendsto (fun i => R i * S i / K i) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ h.square
  · filter_upwards [h.K_top.eventually_ge_atTop 0, h.one_le] with i hi h1
    exact div_nonneg (mul_nonneg (by linarith [h1.1, h1.2]) (by linarith [h1.1])) hi
  · filter_upwards [h.K_top.eventually_ge_atTop 0, h.one_le] with i hi h1
    exact div_le_div_of_nonneg_right (by nlinarith [h1.1, h1.2]) hi

theorem groupSquare_tendsto (C κ c₁ : ℝ) :
    Tendsto (fun i => groupSquare C κ c₁ (S i) (R i) (K i)) atTop (𝓝 0) := by
  have h1 := (h.mixed.const_mul (4 * driftConstant κ * C^2)).add
    (h.square.const_mul (2 * C^2 / (κ * c₁)))
  simp only [mul_zero, add_zero] at h1
  refine h1.congr fun i => ?_
  unfold groupSquare
  simp only [div_eq_mul_inv, mul_inv]; ring

theorem R_top : Tendsto R atTop atTop := by
  have h1 : Tendsto (fun i => S i / R i) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h.ratio, ?_⟩
    filter_upwards [h.one_le] with i hi
    have h1 : 0 < S i := by linarith [hi.1]
    exact div_pos h1 (h1.trans_le hi.2)
  refine tendsto_atTop_mono' _ ?_ h1.inv_tendsto_nhdsGT_zero
  filter_upwards [h.one_le] with i hi
  change (S i / R i)⁻¹ ≤ R i
  rw [inv_div]
  exact div_le_self (by linarith [hi.1, hi.2]) hi.1

theorem step_tendsto (C : ℝ) :
    Tendsto (fun i => factorStepSize C (R i) (Real.sqrt (K i))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i => 2 * C^2 / Real.sqrt (K i)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp h.K_top).const_div_atTop _
  have h2 := h1.add (h.R_top.const_div_atTop C)
  rw [add_zero] at h2; exact h2

/-- The step of a factor against the size of a group. -/
theorem step_size_tendsto (C κ c₁ : ℝ) :
    Tendsto (fun i => factorStepSize C (R i) (Real.sqrt (K i)) *
      groupSize C κ c₁ (S i) (R i) (K i)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i => S i / Real.sqrt (K i)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h.small
    · filter_upwards [h.one_le] with i hi
      exact div_nonneg (by linarith [hi.1]) (Real.sqrt_nonneg _)
    · filter_upwards [h.one_le] with i hi
      exact div_le_div_of_nonneg_right hi.2 (Real.sqrt_nonneg _)
  have h2 := ((h1.const_mul (8 * C^3)).add (h.ratio.const_mul (4 * C^2))).add
    ((h.step_tendsto C).mul ((h.groupSquare_tendsto C κ c₁).const_add 1))
  simp only [mul_zero, add_zero, zero_mul] at h2
  refine h2.congr fun i => ?_
  unfold groupSize
  rw [show factorStepSize C (R i) (Real.sqrt (K i)) =
    2 * C^2 / Real.sqrt (K i) + C / R i from rfl]
  ring

theorem driftBudget_tendsto (C κ c₁ : ℝ) :
    Tendsto (fun i => driftBudget C κ c₁ (S i) (R i) (K i) (Real.sqrt (K i))) atTop (𝓝 0) := by
  have h1 := ((h.scale.const_mul (C * (2 * driftConstant κ * C))).add
    (h.step_size_tendsto C κ c₁)).const_mul (2 * C)
  simp only [mul_zero, add_zero] at h1
  refine h1.congr fun i => ?_
  unfold driftBudget; ring

theorem squareBudget_tendsto (C κ c₁ : ℝ) :
    Tendsto (fun i => squareBudget C κ c₁ (S i) (R i) (K i) (Real.sqrt (K i))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun i => factorStepSize C (R i) (Real.sqrt (K i)) * (C * R i)) atTop
      (𝓝 (C^2)) := by
    have h1 := (h.small.const_mul (2 * C^3)).add_const (C^2)
    simp only [mul_zero, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [h.one_le] with i hi
    have : R i ≠ 0 := by linarith [hi.1, hi.2]
    unfold factorStepSize
    rw [add_mul, div_mul_eq_mul_div C, ← mul_assoc C C, mul_div_assoc (C * C), div_self this]; ring
  have h1 := (((h.groupSquare_tendsto C κ c₁).const_mul (2 * C^2)).add
    ((h0.mul (h.step_size_tendsto C κ c₁)).const_mul 2)).const_mul (2 * C^2)
  simp only [mul_zero, add_zero] at h1
  refine h1.congr fun i => ?_
  unfold squareBudget; ring

theorem noiseBudget_tendsto (C κ c₁ : ℝ) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun i => factorNoiseBudget C κ c₁ (e i) (S i) (R i) (K i) (Real.sqrt (K i)))
      atTop (𝓝 0) := by
  have hq := h.square
  have h1 (C : ℝ) : Tendsto (fun i => noiseBudget C κ c₁ (e i) ((R i)^2 / K i)) atTop (𝓝 0) := by
    have h2 := ((((he.add (hq.const_mul (256 * (1/κ + 1/(κ * c₁)) * C^2 + 8 * C * (1 + 1/c₁)))).const_mul
      4).sqrt).const_mul (96 * ((4 * (∑' j : ℕ, (2 * (j : ℝ)) * (Real.sqrt (1 / (1 + κ/2)))^j)) * C +
      4 * Real.sqrt (4 * C)))).add ((hq.const_mul (1 + 1/c₁)).const_mul (3072 * C))
    simp only [mul_zero, add_zero, Real.sqrt_zero] at h2
    exact h2
  have h2 := ((h1 (C^3)).sqrt).const_mul (C^2)
  have h3 := he.mul_const (Real.sqrt (40000 * C))
  have h4 := h.small.const_mul (C^3 * Real.sqrt (40000 * C))
  have h5 : Tendsto (fun i => C^3 / Real.sqrt (K i) *
      (Real.sqrt (16 * C * (S i)^2 + 8 * C^2 * (R i)^2) * Real.sqrt (40000 * C))) atTop (𝓝 0) := by
    have h6 := h.small.const_mul (|C|^3 * Real.sqrt (16 * |C| + 8 * C^2) * Real.sqrt (40000 * C))
    rw [mul_zero] at h6
    refine squeeze_zero_norm' ?_ h6
    filter_upwards [h.one_le] with i h1
    have hR : 0 ≤ R i := by linarith [h1.1, h1.2]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg (K i)), abs_pow,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have h7 : Real.sqrt (16 * C * (S i)^2 + 8 * C^2 * (R i)^2) ≤
        Real.sqrt (16 * |C| + 8 * C^2) * R i := by
      rw [← Real.sqrt_sq hR, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hR]
      refine Real.sqrt_le_sqrt ?_
      have h8 : (S i)^2 ≤ (R i)^2 := pow_le_pow_left₀ (by linarith [h1.1]) h1.2 2
      have h9 := mul_le_mul (le_abs_self C) h8 (sq_nonneg _) (abs_nonneg _)
      linarith
    calc _ ≤ |C|^3 / Real.sqrt (K i) * ((Real.sqrt (16 * |C| + 8 * C^2) * R i) *
          Real.sqrt (40000 * C)) := by gcongr
      _ = _ := by ring
  have h6 := ((h2.add h3).add h5).add h4
  simp only [mul_zero, zero_mul, add_zero, Real.sqrt_zero] at h6
  refine h6.congr fun i => ?_
  unfold factorNoiseBudget; ring

end Rates

/-- The rectangle of radius `⌊R⌋` fits in every split of a valid experiment. -/
theorem CutoffExperiment.Valid.boxRoom {D : CutoffExperiment} {c₁ : ℝ} (hD : D.Valid c₁)
    (hc₁ : 0 < c₁) {κ : ℝ} (hκ : 0 < κ) {S R : ℕ → ℝ}
    (h : Rates S R fun i => ((D.b i).K : ℝ)) :
    ∀ᶠ i in atTop, BoxRoom (D.b i) ⌊R i⌋₊ (R i) κ c₁ := by
  have hsm := h.square.eventually (gt_mem_nhds (show (0:ℝ) < min 1 c₁ / 4 by positivity))
  filter_upwards [hD.size, h.one_le, hsm, h.K_top.eventually_ge_atTop (max 1 (max (2/κ) (2/(κ*c₁))))]
    with i hi h1 hq hK
  obtain ⟨hm, hg, h9, h9'⟩ := hi
  have hK1 : (1:ℝ) ≤ (D.b i).K := (le_max_left _ _).trans hK
  have hKκ := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  have hKκ' := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
  have hK0 : (0:ℝ) < (D.b i).K := by linarith
  have hR : 1 ≤ R i := h1.1.trans h1.2
  have hW : (⌊R i⌋₊ : ℝ) ≤ R i := Nat.floor_le (by linarith)
  have h2 : (R i)^2 < min 1 c₁ / 4 * (D.b i).K := (div_lt_iff₀ hK0).mp hq
  have h3 : 2 * (⌊R i⌋₊ : ℝ) + 2 ≤ min 1 c₁ * (D.b i).K := by nlinarith only [h2, hR, hW]
  have h4 : 2 * (⌊R i⌋₊ : ℝ) + 2 ≤ (D.b i).K :=
    h3.trans (mul_le_of_le_one_left hK0.le (min_le_left _ _))
  have h5 : 2 * (⌊R i⌋₊ : ℝ) + 2 ≤ (D.b i).g :=
    h3.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hK0.le).trans hg)
  have h4' : 2 * ⌊R i⌋₊ + 2 ≤ (D.b i).K := by exact_mod_cast h4
  have h5' : 2 * ⌊R i⌋₊ + 2 ≤ (D.b i).g := by exact_mod_cast h5
  refine ⟨hm, by omega, by omega, hg, hW, ⟨h4', h5'⟩, by omega, by omega, ?_, ?_⟩
  · rw [div_le_iff₀ hκ] at hKκ; linarith
  · rw [div_le_iff₀ (by positivity)] at hKκ'
    have := mul_le_mul_of_nonneg_left hg hκ.le
    linarith

end WindowLong
