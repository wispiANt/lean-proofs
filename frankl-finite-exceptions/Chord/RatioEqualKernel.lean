module

public import Chord.RatioLogCurvature
public import Chord.AnalyticKernel
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Chord

open AnalyticKernel MeasureTheory Set

theorem kernel_closed_form {m : ℝ} (hm₀ : m ≠ 0) (hm₁ : m ≠ 1) (s : ℝ) :
    g m s = (Real.exp ((1-m)*s)-1)/(1-m)+(Real.exp (-m*s)-1)/m := by
  rw [g_eq_exp_integrals]
  have hexp (a : ℝ) (ha : a ≠ 0) : (∫ r in 0..s, Real.exp (a*r)) = (Real.exp (a*s)-1)/a := by
    have hd (t : ℝ) : HasDerivAt (fun r => Real.exp (a*r)/a) (Real.exp (a*t)) t := by
      have h := (((hasDerivAt_id t).const_mul a).exp).div_const a
      simpa only [id_eq,mul_one,mul_div_cancel_right₀ _ ha] using h
    have hc : Continuous (fun r : ℝ => Real.exp (a*r)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 s)]
    simp only [mul_zero,Real.exp_zero,sub_div]
  rw [hexp (1-m) (sub_ne_zero.mpr hm₁.symm),hexp (-m) (neg_ne_zero.mpr hm₀),div_neg,sub_neg_eq_add]

theorem equal_kernel_exp_relation {m s t : ℝ} (hm₀ : m ≠ 0) (hm₁ : m ≠ 1)
    (hg : g m s = g m t) :
    m*Real.exp s*(Real.exp (s-t)-Real.exp (m*(s-t))) =
      (1-m)*(Real.exp (m*(s-t))-1)*Real.exp (s-t) := by
  rw [kernel_closed_form hm₀ hm₁,kernel_closed_form hm₀ hm₁] at hg
  let U := Real.exp (s-t)
  let V := Real.exp (m*(s-t))
  let P := Real.exp s
  let R := Real.exp (-m*s)
  have hU : 0 < U := Real.exp_pos _
  have hV : 0 < V := Real.exp_pos _
  have hR : 0 < R := Real.exp_pos _
  have h₁ : Real.exp ((1-m)*s) = P*R := by
    dsimp only [P,R]
    rw [← Real.exp_add]
    congr 1
    ring
  have h₂ : Real.exp ((1-m)*t) = P*R*V/U := by
    dsimp only [P,R,V,U]
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_sub]
    congr 1
    ring
  have h₃ : Real.exp (-m*t) = R*V := by
    dsimp only [R,V]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h₁,h₂,h₃] at hg
  change (P*R-1)/(1-m)+(R-1)/m = (P*R*V/U-1)/(1-m)+(R*V-1)/m at hg
  have hm' : 1-m ≠ 0 := sub_ne_zero.mpr hm₁.symm
  have he := congrArg (fun x : ℝ => x*((1-m)*m*U)) hg
  change (m*P*(U-V) = (1-m)*(V-1)*U)
  apply (mul_right_inj' hR.ne').mp
  field_simp [hm₀,hm',hU.ne'] at he
  linear_combination he

theorem density_ratio_equal_kernel {m δ s t : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hs : 0 < s) (ht : t < 0) (hg : g m s = g m t) :
    (Real.exp ((1-m-δ)*s)/|integrand m s|)/(Real.exp ((1-m-δ)*t)/|integrand m t|) =
      Real.exp (-(δ+m)*(s-t))*splitExponential m (s-t)/splitExponential m (-(s-t)) := by
  let S := s-t
  let U := Real.exp S
  let V := Real.exp (m*S)
  let P := Real.exp s
  have hU : 0 < U := Real.exp_pos _
  have hV : 0 < V := Real.exp_pos _
  have hP : 1 < P := Real.one_lt_exp_iff.mpr hs
  have hδ : 0 < S := sub_pos.mpr (ht.trans hs)
  have hN : 0 < splitExponential m (-S) :=
    splitExponential_pos hm₀ hm₁ (neg_ne_zero.mpr hδ.ne')
  have hM : splitExponential m S = 1-m-V+m*U := rfl
  have hN' : splitExponential m (-S) = 1-m-V⁻¹+m*U⁻¹ := by
    simp only [splitExponential, mul_neg, Real.exp_neg, U, V]
  have hrel : m*P*(U-V) = (1-m)*(V-1)*U :=
    equal_kernel_exp_relation hm₀.ne' hm₁.ne hg
  have hex : Real.exp t = P/U := by
    dsimp only [P,U,S]
    rw [← Real.exp_sub,sub_sub_cancel]
  have h₁ : 0 ≤ integrand m s :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hP.le)
  have h₂ : integrand m t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (Real.exp_lt_one_iff.mpr ht).le)
  have healgebra : (1-P/U)/(P-1) = splitExponential m S/(U*V*splitExponential m (-S)) := by
    apply (div_eq_div_iff (sub_pos.mpr hP).ne'
      (mul_pos (mul_pos hU hV) hN).ne').mpr
    have hk : U*V*splitExponential m (-S) = (1-m)*U*V-U+m*V := by
      rw [hN']
      field_simp [hU.ne',hV.ne']
    rw [hM,hk]
    field_simp [hU.ne']
    linear_combination -(U-1)*hrel
  rw [abs_of_nonneg h₁,abs_of_nonpos h₂]
  have heq :
      (Real.exp ((1-m-δ)*s)/integrand m s)/(Real.exp ((1-m-δ)*t)/(-integrand m t)) =
        Real.exp ((1-δ)*S)*((1-P/U)/(P-1)) := by
    unfold integrand
    rw [← hex]
    have hA : (Real.exp ((1-m-δ)*s)/Real.exp (-m*s))/
        (Real.exp ((1-m-δ)*t)/Real.exp (-m*t)) = Real.exp ((1-δ)*S) := by
      simp only [← Real.exp_sub,S]
      congr 1
      ring
    rw [← hA]
    have ht' : Real.exp t-1 ≠ 0 := (sub_neg.mpr (Real.exp_lt_one_iff.mpr ht)).ne
    have hs' : Real.exp s-1 ≠ 0 := (sub_pos.mpr hP).ne'
    dsimp only [P]
    field_simp [ht',hs']
    ring
  rw [heq,healgebra,← mul_div_assoc]
  have h : Real.exp ((1-δ)*S)/(U*V) = Real.exp (-(δ+m)*S) := by
    dsimp only [U,V]
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  have hfinal : Real.exp ((1-δ)*S)*splitExponential m S/(U*V*splitExponential m (-S)) =
      Real.exp ((1-δ)*S)/(U*V)*splitExponential m S/splitExponential m (-S) := by ring
  rw [hfinal,h]

end Chord
