module

public import Lee.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

public section

namespace Lee
open Real Filter
open scoped Topology

variable {q d : ℕ} {lo hi : ℝ}

theorem uniform_lower (hq : 2 ≤ q) (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ {α : Type} [DecidableEq α]
      (V : Finset α) (H : Finset (Finset α)), Regular V H (q+1) d →
      ∀ z ∈ Set.Icc lo hi, V.card * pressure (q+1) d z - log (Z H z) ≤
        C * V.card * error (q+1) d := by
  let b := lo^(-1/((q+1 : ℕ) : ℝ))
  let a := 2*density q*√(cutoff q)
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 < a := by unfold a density cutoff; positivity
  have hk : (0 : ℝ) < ((q+1 : ℕ) : ℝ) := by positivity
  have hc : 0 < lowerConst q hi b := by
    have hl := log_pos (by norm_num : (1 : ℝ) < 2)
    have hf := fee_pos q hhi (one_le_exp_iff.mpr zero_le_one)
    unfold lowerConst
    positivity
  refine ⟨b^2 + lowerConst q hi b,by positivity,?_⟩
  have ht : Tendsto (fun d => b * scale (q+1) d) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (div_pos one_pos hk)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def,scale,neg_div] using h.const_mul b
  have hl : ∀ᶠ d : ℕ in atTop, 1 ≤ log d :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds (show 0 < 1/(a^2*hi) by positivity)),
    hl,rate_compare (show 3 ≤ q+1 by omega),eventually_gt_atTop 0] with d h₁ h₂ hlog hr hd
  intro α inst V H g z hz
  have hz' := hlo.trans_le hz.1
  let x := (z*d)^(-1/((q+1 : ℕ) : ℝ))
  obtain ⟨hx,_,hw⟩ := initial_scale (show 0 < q+1 by omega) hz' hd (show x = _ from rfl)
  rw [Nat.add_sub_cancel] at hw
  have hxb : x ≤ b*scale (q+1) d := by
    unfold x
    rw [Real.mul_rpow hz'.le (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hlo hz.1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hk.le)) (scale_pos _ hd).le
  have hx' := hxb.trans_lt h₁
  have hs : a ≤ √(d*x^q) := by
    rw [hw]
    apply le_sqrt_of_sq_le
    rw [← one_div,le_div_iff₀ (by positivity)]
    have h₃ := (lt_div_iff₀ (by positivity)).mp (hxb.trans_lt h₂)
    linarith only [h₃,mul_le_mul_of_nonneg_left hz.2 (by positivity : 0 ≤ a^2*x)]
  have hf := lower_finite g hq hd hz' hz.2 hx hx' hs
  have he := potential_approx (q := q) hz' hd (show x = _ by unfold x; push_cast; rfl) hx'
  have hsq : x^2 ≤ b^2*error (q+1) d := by
    refine (pow_le_pow_left₀ hx.le hxb 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ((scale_square (by omega) hd).trans hr.1) (sq_nonneg _)
  have hu := (budget_bound hd hz' hz.2 hb hlog (show x = _ from rfl) hx' hxb).trans
    (mul_le_mul_of_nonneg_left hr.2 hc.le)
  have hn := Nat.cast_nonneg (α := ℝ) V.card
  linarith only [hf,mul_le_mul_of_nonneg_left he hn,mul_le_mul_of_nonneg_left hsq hn,
    mul_le_mul_of_nonneg_left hu hn]

theorem count {k : ℕ} (hk : 3 ≤ k) (hlo : 0 < lo) (hle : lo ≤ hi) :
    CountBound k lo hi := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨C,hC,hu⟩ := uniform_upper hk hlo
  obtain ⟨B,hB,hl⟩ := uniform_lower (show 2 ≤ q by omega) hlo (hlo.trans_le hle)
  refine ⟨max C B,lt_max_of_lt_left hC,?_⟩
  filter_upwards [hu,hl,rate_compare hk,eventually_gt_atTop 1] with d h₁ h₂ h₃ hd
  intro α inst V H g z hz
  have he := error_pos (q+1) hd
  rw [abs_sub_le_iff]
  constructor
  · refine (h₁ V H g z hz.1).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      h₃.1 (by unfold upperRate; positivity) (by positivity)
  · exact (h₂ V H g z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) he.le)

end Lee
