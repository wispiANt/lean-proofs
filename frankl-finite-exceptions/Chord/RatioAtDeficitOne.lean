module

public import Chord.RatioHalfJ
public import Chord.TiltJDeficit
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! Strict comparison of the half-line integrals at unit deficit.
The pointwise inequality follows directly from convexity of sinh. -/

open MeasureTheory Set Filter
open scoped Topology

namespace Chord

private theorem splitExponential_ratio_lt_exp {m s : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hs : 0 < s) :
    splitExponential m s < Real.exp ((1+m)*s)*splitExponential m (-s) := by
  let a := (1-m)*s/2
  let b := (1+m)*s/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a,b]; nlinarith only [mul_pos hm₀ hs]
  have hb : 0 < b := ha.trans hab
  let w := a/b
  have hw : 0 < w := div_pos ha hb
  have hw₁ : w < 1 := (div_lt_one hb).mpr hab
  have hconv : StrictConvexOn ℝ (Ici 0) Real.sinh := by
    apply strictConvexOn_of_deriv2_pos (convex_Ici 0) Real.continuous_sinh.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    change 0 < deriv (deriv Real.sinh) x
    rw [Real.deriv_sinh,Real.deriv_cosh]
    exact Real.sinh_pos_iff.mpr hx
  have h := hconv.2 (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) (mem_Ici.mpr hb.le)
    hb.ne (sub_pos.mpr hw₁) hw (sub_add_cancel 1 w)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.sinh_zero] at h
  rw [show w*b = a from div_mul_cancel₀ _ hb.ne'] at h
  have hw' : w = (1-m)/(1+m) := by
    dsimp only [w,a,b]
    have h : 0 < 1+m := by positivity
    field_simp [hs.ne',h.ne']
  rw [hw',div_mul_eq_mul_div] at h
  have h₁ : (1+m)*Real.sinh a < (1-m)*Real.sinh b := by
    have hpos : 0 < 1+m := by positivity
    have hh := (lt_div_iff₀ hpos).mp h
    simpa only [mul_comm (Real.sinh a)] using hh
  have he : Real.exp ((1+m)*s)*splitExponential m (-s)-splitExponential m s =
      2*Real.exp b*((1-m)*Real.sinh b-(1+m)*Real.sinh a) := by
    unfold splitExponential
    rw [Real.sinh_eq,Real.sinh_eq]
    have hBb : (1+m)*s = b+b := by dsimp [b]; ring
    have hba : b+a = s := by dsimp [a,b]; ring
    have hban : b+(-a) = m*s := by dsimp [a,b]; ring
    have h₀ : (1+m)*s+m*(-s) = s := by ring
    have h₃ : (1+m)*s+(-s) = m*s := by ring
    have hL : Real.exp ((1+m)*s)*((1-m)-Real.exp (m*(-s))+m*Real.exp (-s)) =
        (1-m)*Real.exp ((1+m)*s)-Real.exp s+m*Real.exp (m*s) := by
      rw [mul_add,mul_sub,mul_comm _ (1-m),← Real.exp_add,mul_left_comm _ m,← Real.exp_add,h₀,h₃]
    have hR₁ : Real.exp b*Real.exp b = Real.exp ((1+m)*s) := by rw [← Real.exp_add,← hBb]
    have hR₂ : Real.exp b*Real.exp (-b) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    have hR₃ : Real.exp b*Real.exp a = Real.exp s := by rw [← Real.exp_add,hba]
    have hR₄ : Real.exp b*Real.exp (-a) = Real.exp (m*s) := by rw [← Real.exp_add,hban]
    rw [hL]
    linear_combination -(1-m)*hR₁+(1-m)*hR₂+(1+m)*hR₃-(1+m)*hR₄
  apply sub_pos.mp
  rw [he]
  exact mul_pos (by positivity) (sub_pos.mpr h₁)

theorem kernelDensity_lt_at_deficit_one {m t : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (ht : 0 < t) :
    kernelDensity (sub_pos.mpr hm₁) 0 t < kernelDensity hm₀ 1 t := by
  let S := facingDistance hm₀ hm₁ t
  have hS : 0 < S := add_pos (halfKernelInverse_spec (sub_pos.mpr hm₁) ht).1
    (halfKernelInverse_spec hm₀ ht).1
  have hs := splitExponential_ratio_lt_exp hm₀ hm₁ hS
  have hF := kernelDensity_pos (sub_pos.mpr hm₁) 0 ht
  have hH := kernelDensity_pos hm₀ 1 ht
  have hlog := kernelDensity_log_ratio hm₀ hm₁ (δ := 1) ht
  change Real.log (kernelDensity (sub_pos.mpr hm₁) (1-1) t/kernelDensity hm₀ 1 t) =
    logSplitSkew m S+((2-m)/3-1)*S at hlog
  rw [sub_self] at hlog
  have hM := splitExponential_pos hm₀ hm₁ hS.ne'
  have hN := splitExponential_pos hm₀ hm₁ (neg_ne_zero.mpr hS.ne')
  have h := Real.log_lt_log hM hs
  rw [Real.log_mul (Real.exp_pos _).ne' hN.ne',Real.log_exp] at h
  have hp : Real.log (kernelDensity (sub_pos.mpr hm₁) 0 t/kernelDensity hm₀ 1 t) < 0 := by
    rw [hlog,logSplitSkew]
    nlinarith only [h]
  have hp' : kernelDensity (sub_pos.mpr hm₁) 0 t/kernelDensity hm₀ 1 t < 1 :=
    (Real.log_neg_iff (div_pos hF hH)).mp hp
  exact (div_lt_one hH).mp hp'

end Chord
