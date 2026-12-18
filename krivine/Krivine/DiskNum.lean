module
public import Krivine.Transfer
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Krivine.Disk

theorem radius_lt : (29:ℝ)/20 < Real.pi/2 := by linarith [Real.pi_gt_three]

theorem sin_lb : (992:ℝ)/1000 < Real.sin (29/20) := by
  rw [← Real.cos_pi_div_two_sub]
  have h : Real.pi / 2 - 29 / 20 ≤ 1 / 8 := by linarith [Real.pi_lt_d2]
  have h' := pow_le_pow_left₀ (sub_nonneg.mpr radius_lt.le) h 2
  exact lt_of_lt_of_le (by linarith) Real.one_sub_sq_div_two_le_cos

theorem cos_lb : (12:ℝ)/100 < Real.cos (29/20) := by
  rw [← Real.sin_pi_div_two_sub]
  have h : Real.pi / 2 - 29 / 20 ≤ 1 / 8 := by linarith [Real.pi_lt_d2]
  have h' := pow_le_pow_left₀ (sub_nonneg.mpr radius_lt.le) h 3
  linarith [Real.sin_ge_sub_cube (sub_nonneg.mpr radius_lt.le), Real.pi_gt_d4]

theorem exp_bounds : 4 < Real.exp (29/20) ∧ Real.exp (29/20) < 43/10 := by
  have h := Real.exp_bound (x := 29/40) (by norm_num) (n := 6) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hl : 2 < Real.exp (29/40) := by linarith [(abs_le.mp h).1]
  have hu : Real.exp (29/40) < 207/100 := by linarith [(abs_le.mp h).2]
  rw [show (29:ℝ)/20 = 29/40 + 29/40 by ring, Real.exp_add]
  constructor <;> nlinarith

theorem sinh_ub : Real.sinh (29/20) < 21/10 := by
  rw [Real.sinh_eq, Real.exp_neg]
  have h := inv_anti₀ (Real.exp_pos (29/20)) exp_bounds.2.le
  norm_num at h
  linarith [exp_bounds.2]

theorem cosh_ub : Real.cosh (29/20) < 23/10 := by
  rw [Real.cosh_eq, Real.exp_neg]
  have h := inv_anti₀ (by norm_num : (0:ℝ) < 4) exp_bounds.1.le
  norm_num at h
  linarith [exp_bounds.2]

theorem denom_lb {μ : ℝ} (hμ : 9/10 ≤ μ) :
    1138/1000 ≤ Real.sin (29/20) + μ * Real.sin (29/20)^3 / 6 := by
  calc
    (1138:ℝ)/1000 ≤ 992/1000 + (9/10)*(992/1000)^3 / 6 := by norm_num
    _ ≤ _ := by have := sin_lb.le; gcongr

theorem diff_ub {μ : ℝ} (hμ : μ ≤ 1) :
    (1-μ) * (Real.sinh (29/20) / Real.cos (29/20))^2 * (29/20) / 3 ≤ 149 * (1-μ) := by
  have hc := cos_lb.le
  have hcp : 0 < Real.cos (29/20) := by linarith
  have hs := sinh_ub.le
  have hsp : 0 ≤ Real.sinh (29/20) := Real.sinh_nonneg_iff.mpr (by norm_num)
  have hd := sub_nonneg.mpr hμ
  calc
    _ ≤ (1-μ) * ((21/10) / (12/100))^2 * (29/20) / 3 := by gcongr
    _ ≤ _ := by linarith


open Filter Topology

theorem exists_radius {μ : ℝ} (hμ : 0 < μ) :
    ∃ r : ℝ, 0 < r ∧ r < Real.pi / 2 ∧ 1 < Real.sin r + μ * Real.sin r ^ 3 / 6 := by
  let f (r : ℝ) := Real.sin r + μ * Real.sin r ^ 3 / 6
  let a := Real.pi / 2
  have hf : ContinuousAt f a := by unfold f; fun_prop
  have ha : 0 < a := Real.pi_div_two_pos
  have hb : 1 < f a := by simp [f, a, hμ]
  have hc : ∀ᶠ r in 𝓝[<] a, 0 < r ∧ r < a ∧ 1 < f r := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha),
      self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hf.eventually (lt_mem_nhds hb))]
      with r hr hs ht
    exact ⟨hr, hs, ht⟩
  exact hc.exists

end Krivine.Disk
