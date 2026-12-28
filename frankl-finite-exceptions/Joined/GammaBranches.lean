module

public import Mathlib.Topology.Order.IntermediateValue
public import Joined.GammaCurvature

@[expose] public section

/-! Pairing the two branches of the gamma phase in Lemma 5.2. -/

open Set Filter
open scoped Topology

noncomputable section

namespace Diffuse

def gammaLower (x : ℝ) : ℝ := if x = 0 then 1 else x / (Real.exp x - 1)

def gammaUpper (x : ℝ) : ℝ := gammaLower x + x

def gammaPhase (x : ℝ) : ℝ := x - 1 - Real.log x

theorem gammaLower_formula {x : ℝ} (hx : 0 < x) :
    gammaLower x = x / (Real.exp x - 1) := by simp [gammaLower, hx.ne']

private theorem exp_sub_one_pos {x : ℝ} (hx : 0 < x) : 0 < Real.exp x - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)

theorem gammaLower_pos {x : ℝ} (hx : 0 < x) : 0 < gammaLower x := by
  rw [gammaLower_formula hx]
  exact div_pos hx (exp_sub_one_pos hx)

theorem gammaLower_lt_one {x : ℝ} (hx : 0 < x) : gammaLower x < 1 := by
  rw [gammaLower_formula hx, div_lt_one (exp_sub_one_pos hx)]
  linarith [Real.add_one_lt_exp hx.ne']

theorem gammaUpper_eq_exp_mul {x : ℝ} (hx : 0 < x) :
    gammaUpper x = Real.exp x * gammaLower x := by
  rw [gammaUpper, gammaLower_formula hx]
  field_simp [(exp_sub_one_pos hx).ne']
  ring

theorem gammaUpper_gt_one {x : ℝ} (hx : 0 < x) : 1 < gammaUpper x := by
  rw [gammaUpper_eq_exp_mul hx, gammaLower_formula hx, mul_div_assoc',
    one_lt_div (exp_sub_one_pos hx)]
  have h := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')) (Real.exp_pos x)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

private theorem gammaLower_ge_exp_neg {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ gammaLower x := by
  rw [gammaLower_formula hx, le_div_iff₀ (exp_sub_one_pos hx),
    mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith [Real.add_one_le_exp (-x)]

theorem gammaLower_hasDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt gammaLower (-gammaN₂ x / (Real.exp x - 1) ^ 2) x := by
  have heq : (fun t : ℝ => t / (Real.exp t - 1)) =ᶠ[𝓝 x] gammaLower := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using (gammaLower_formula ht).symm
  apply HasDerivAt.congr_of_eventuallyEq _ heq.symm
  have h := (hasDerivAt_id x).div ((Real.hasDerivAt_exp x).sub_const 1) (exp_sub_one_pos hx).ne'
  convert h using 1
  · rfl
  · simp only [id_eq, one_mul, gammaN₂]
    ring

theorem gammaUpper_hasDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt gammaUpper (Real.exp x * gammaN₁ x / (Real.exp x - 1) ^ 2) x := by
  convert (gammaLower_hasDeriv hx).add (hasDerivAt_id x) using 1
  · rfl
  · unfold gammaN₁ gammaN₂
    field_simp [(exp_sub_one_pos hx).ne']
    ring

private theorem gammaLower_cont : ContinuousOn gammaLower (Ici 0) := by
  intro x hx
  rcases (mem_Ici.mp hx).eq_or_lt with rfl | hx₀
  · change Tendsto gammaLower (𝓝[Ici 0] 0) (𝓝 (gammaLower 0))
    rw [show gammaLower 0 = 1 by simp [gammaLower]]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝[Ici 0] 0) (𝓝 1) by
        have h : Continuous (fun x : ℝ => Real.exp (-x)) := by fun_prop
        have ht : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝 (0 : ℝ))
            (𝓝 (Real.exp (-(0 : ℝ)))) := h.continuousAt
        simpa using ht.mono_left (nhdsWithin_le_nhds (s := Ici (0 : ℝ))))
      tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht
      · simp [gammaLower]
      · exact gammaLower_ge_exp_neg ht
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht
      · simp [gammaLower]
      · exact (gammaLower_lt_one ht).le
  · exact (gammaLower_hasDeriv hx₀).continuousAt.continuousWithinAt

private theorem gammaUpper_cont : ContinuousOn gammaUpper (Ici 0) := gammaLower_cont.add continuousOn_id

theorem gammaLower_strictAnti : StrictAntiOn gammaLower (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) gammaLower_cont
  intro x hx
  rw [interior_Ici] at hx
  rw [(gammaLower_hasDeriv hx).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (gammaN₂_pos (mem_Ioi.mp hx).ne'))
    (sq_pos_of_pos (exp_sub_one_pos hx))

theorem gammaUpper_strictMono : StrictMonoOn gammaUpper (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) gammaUpper_cont
  intro x hx
  rw [interior_Ici] at hx
  rw [(gammaUpper_hasDeriv hx).deriv]
  exact div_pos (mul_pos (Real.exp_pos x) (gammaN₁_pos (mem_Ioi.mp hx).ne'))
    (sq_pos_of_pos (exp_sub_one_pos hx))

theorem gammaLower_image : gammaLower '' Ioi 0 = Ioo 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨gammaLower_pos hx, gammaLower_lt_one hx⟩
  · intro y hy
    let t := 4 / y
    have ht : 0 < t := div_pos (by norm_num) hy.1
    have hyt : gammaLower t ≤ y := by
      rw [gammaLower_formula ht, div_le_iff₀ (exp_sub_one_pos ht)]
      have h := Real.quadratic_le_exp_of_nonneg ht.le
      have hy₀ := mul_le_mul_of_nonneg_left h hy.1.le
      have hty : t * y = 4 := by dsimp [t]; field_simp [hy.1.ne']
      nlinarith [mul_nonneg ht.le hy.1.le]
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc' ht.le
      (gammaLower_cont.mono (fun _ h => h.1)) (show y ∈ Icc (gammaLower t) (gammaLower 0) from
        ⟨hyt, by simpa [gammaLower] using hy.2.le⟩)
    refine ⟨x, lt_of_le_of_ne hx.1 ?_, hxy⟩
    intro heq
    have he : gammaLower 0 = y := by simpa only [← heq] using hxy
    rw [show gammaLower 0 = 1 by simp [gammaLower]] at he
    exact (ne_of_gt hy.2) he

theorem gammaUpper_image : gammaUpper '' Ioi 0 = Ioi 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact gammaUpper_gt_one hx
  · intro y hy
    have hy₀ := zero_lt_one.trans (mem_Ioi.mp hy)
    have hyy : y ≤ gammaUpper y := by
      unfold gammaUpper
      linarith [gammaLower_pos hy₀]
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hy₀.le
      (gammaUpper_cont.mono (fun _ h => h.1)) (show y ∈ Icc (gammaUpper 0) (gammaUpper y) from
        ⟨by simpa [gammaUpper, gammaLower] using (mem_Ioi.mp hy).le, hyy⟩)
    refine ⟨x, lt_of_le_of_ne hx.1 ?_, hxy⟩
    intro heq
    have he : gammaUpper 0 = y := by simpa only [← heq] using hxy
    rw [show gammaUpper 0 = 1 by simp [gammaUpper, gammaLower]] at he
    exact (ne_of_lt (mem_Ioi.mp hy)) he

theorem gammaPhase_pair {x : ℝ} (hx : 0 < x) :
    gammaPhase (gammaUpper x) = gammaPhase (gammaLower x) := by
  unfold gammaPhase
  have hlog : Real.log (gammaUpper x) = x + Real.log (gammaLower x) := by
    rw [gammaUpper_eq_exp_mul hx, Real.log_mul (Real.exp_pos _).ne' (gammaLower_pos hx).ne',
      Real.log_exp]
  rw [hlog, gammaUpper]
  ring

theorem gammaPhase_strictMono : StrictMonoOn gammaPhase (Ioi 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx
    have hx₀ : 0 < x := zero_lt_one.trans hx
    exact ((continuous_id.sub continuous_const).continuousAt.sub
      (Real.continuousAt_log hx₀.ne')).continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx₀ : 0 < x := zero_lt_one.trans hx
    have h := ((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log hx₀.ne')
    have h' : deriv gammaPhase x = 1 - x⁻¹ := by
      exact h.deriv
    rw [h', sub_pos]
    exact inv_lt_one_of_one_lt₀ hx

end Diffuse
