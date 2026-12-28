module

public import Joined.WindowMerge.GaussianSmoothing

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
namespace WindowMerge

theorem smoothing_width (U a b η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ U*(Real.sqrt (a*ε)+Real.sqrt (b*ε)) < η := by
  have h : Continuous (fun ε : ℝ => U*(Real.sqrt (a*ε)+Real.sqrt (b*ε))) := by fun_prop
  have ht := (h.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  have h₀ : U*(Real.sqrt (a*0)+Real.sqrt (b*0)) < η := by simpa using hη
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hq : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  exact (hp.and (hq.and (ht.eventually (gt_mem_nhds h₀)))).exists

theorem scaled_kernel_pointwise (D L τ A B Q : ℕ → ℝ) (a b U K T q η : ℝ)
    (hU : 0 ≤ U) (hτ : ∀ n, 0 < τ n) (hτ₀ : Tendsto τ atTop (𝓝 0))
    (hL : ∀ n, |L n| ≤ K*τ n) (hQ : Tendsto Q atTop (𝓝 q))
    (ha : ∀ᶠ n in atTop, A n ≤ a) (hb : ∀ᶠ n in atTop, B n ≤ b)
    (hη : U*(Real.sqrt a+Real.sqrt b) < η)
    (he : ∀ᶠ n in atTop, |D n-L n*Q n| ≤ U*τ n*(Real.sqrt (A n)+Real.sqrt (B n))+T*(τ n)^2) :
    ∀ᶠ n in atTop, |D n-L n*q| ≤ η*τ n := by
  have hl : Tendsto (fun n => U*(Real.sqrt a+Real.sqrt b)+T*τ n+K*|Q n-q|) atTop
      (𝓝 (U*(Real.sqrt a+Real.sqrt b))) := by
    simpa using (tendsto_const_nhds (x := U*(Real.sqrt a+Real.sqrt b)) |>.add
      (hτ₀.const_mul T)).add ((hQ.sub_const q).abs.const_mul K)
  filter_upwards [ha,hb,he,hl.eventually (gt_mem_nhds hη)] with n hn hm hkn ht
  rw [show D n-L n*q = D n-L n*Q n+L n*(Q n-q) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hn) (Real.sqrt_le_sqrt hm))
    (mul_nonneg hU (hτ n).le)
  have h₂ := mul_le_mul_of_nonneg_right (hL n) (abs_nonneg (Q n-q))
  change U*(Real.sqrt a+Real.sqrt b)+T*τ n+K*|Q n-q| < η at ht
  linarith only [h₁,h₂,hkn,mul_lt_mul_of_pos_right ht (hτ n)]
end WindowMerge
