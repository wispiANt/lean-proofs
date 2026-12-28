module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Joined.WindowMerge.SplitKernelHolder

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WindowMerge

noncomputable section

private theorem clip_power_integrable (R r : ℝ) (hR : 0 ≤ R) (hr : -1 < r) :
    IntegrableOn (fun x : ℝ => x^r) (Ioc 0 R) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp (intervalIntegral.intervalIntegrable_rpow' hr))

private theorem clip_power_integral (R r : ℝ) (hR : 0 ≤ R) (hr : -1 < r) :
    (∫ x in Ioc (0:ℝ) R, x^r) = R^(r+1)/(r+1) := by
  rw [← intervalIntegral.integral_of_le hR,integral_rpow (Or.inl hr),
    Real.zero_rpow (by linarith : r+1 ≠ 0),sub_zero]

/-- A clipped mixed term with the two Hölder exponents used for the
first-derivative contribution in §14.1. -/
theorem split_mixed_kernel_power (A B : ℝ → ℝ) (R u p : ℝ)
    (hR : 0 < R) (hu : 1 ≤ u) (hp : u < p)
    (hA₀ : ∀ x, 0 ≤ A x) (hB₀ : ∀ x, 0 ≤ B x)
    (hiA : IntegrableOn (fun x => x^(u-1)*A x) (Ioc 0 R))
    (hiB : IntegrableOn (fun x => x^(u-1)*B x) (Ioc 0 R)) :
    let s := 1-1/p
    let t := 1/p
    let k := (u-1)/(p-1)
    (∫ x in Ioc (0:ℝ) R, x^(u-1)*(A x)^s)*(∫ y in Ioc (0:ℝ) R, (B y)^t) ≤
      (R/(u^t*(1-k)^s))*
        (∫ x in Ioc (0:ℝ) R, x^(u-1)*A x)^s*
        (∫ y in Ioc (0:ℝ) R, y^(u-1)*B y)^t := by
  let s := 1-1/p
  let t := 1/p
  let k := (u-1)/(p-1)
  let m := volume.restrict (Ioc (0:ℝ) R)
  let F (x : ℝ) := x^(u-1)*A x
  let G (x : ℝ) := x^(u-1)*B x
  have hp₀ : 0 < p := by linarith
  have hpn : p ≠ 0 := hp₀.ne'
  have hp₁ : 0 < p-1 := by linarith
  have ht : 0 < t := div_pos zero_lt_one hp₀
  have hs : 0 < s := by
    dsimp only [s]
    have h := (div_lt_iff₀ hp₀).2 (by linarith : (1:ℝ) < 1*p)
    linarith only [h]
  have hst : s+t=1 := by dsimp only [s,t]; ring
  have hk : k < 1 := (div_lt_iff₀ hp₁).2 (by linarith)
  have hpos : ∀ᵐ x ∂m, 0 < x := (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1
  have hFa : ∀ᵐ x ∂m, 0 ≤ F x :=
    hpos.mono fun x h => mul_nonneg (Real.rpow_nonneg h.le _) (hA₀ x)
  have hGb : ∀ᵐ x ∂m, 0 ≤ G x :=
    hpos.mono fun x h => mul_nonneg (Real.rpow_nonneg h.le _) (hB₀ x)
  have h₁ := integral_complementary_powers m F (fun x => x^(u-1)) s t hs ht hst hFa
    (hpos.mono fun x h => Real.rpow_nonneg h.le _) hiA (clip_power_integrable R (u-1) hR.le (by linarith))
  have h₂ := integral_complementary_powers m (fun x => x^(-k)) G s t hs ht hst
    (hpos.mono fun x h => Real.rpow_nonneg h.le _) hGb (clip_power_integrable R (-k) hR.le (by linarith)) hiB
  have he₁ : (fun x => (F x)^s*(x^(u-1))^t) =ᵐ[m] fun x => x^(u-1)*(A x)^s := by
    filter_upwards [hpos] with x hx
    simp only [F,Real.mul_rpow (Real.rpow_nonneg hx.le _) (hA₀ _),← Real.rpow_mul hx.le]
    rw [mul_right_comm,← Real.rpow_add hx,← mul_add,hst,mul_one]
  have he₂ : (fun x => (x^(-k))^s*(G x)^t) =ᵐ[m] fun x => (B x)^t := by
    filter_upwards [hpos] with x hx
    simp only [G,Real.mul_rpow (Real.rpow_nonneg hx.le _) (hB₀ _),← mul_assoc,← Real.rpow_mul hx.le]
    rw [← Real.rpow_add hx]
    have hkθ : (-k)*s+(u-1)*t = 0 := by
      dsimp only [k,s,t]
      field_simp
      ring
    rw [hkθ,Real.rpow_zero,one_mul]
  rw [integral_congr_ae he₁] at h₁
  rw [integral_congr_ae he₂] at h₂
  have hRᵤ : (∫ x, x^(u-1) ∂m) = R^u/u := by
    rw [show (∫ x, x^(u-1) ∂m) = ∫ x in Ioc (0:ℝ) R, x^(u-1) from rfl,
      clip_power_integral R (u-1) hR.le (by linarith),show u-1+1=u by ring]
  have hRₖ : (∫ x, x^(-k) ∂m) = R^(1-k)/(1-k) := by
    rw [show (∫ x, x^(-k) ∂m) = ∫ x in Ioc (0:ℝ) R, x^(-k) from rfl,
      clip_power_integral R (-k) hR.le (by linarith),show -k+1=1-k by ring]
  rw [hRᵤ] at h₁
  rw [hRₖ] at h₂
  have hcoef : (R^u/u)^t*(R^(1-k)/(1-k))^s = R/(u^t*(1-k)^s) := by
    rw [Real.div_rpow (Real.rpow_nonneg hR.le _) (by linarith : 0 ≤ u),
      Real.div_rpow (Real.rpow_nonneg hR.le _) (by linarith : 0 ≤ 1-k),div_mul_div_comm,
      ← Real.rpow_mul hR.le,← Real.rpow_mul hR.le,← Real.rpow_add hR]
    have hθ : u*t+(1-k)*s=1 := by
      dsimp only [k,s,t]
      field_simp
      ring
    rw [hθ,Real.rpow_one]
  have hBint : 0 ≤ ∫ y, (B y)^t ∂m := integral_nonneg fun y => Real.rpow_nonneg (hB₀ y) _
  have hAint : 0 ≤ (∫ x, F x ∂m)^s*(R^u/u)^t :=
    mul_nonneg (Real.rpow_nonneg (integral_nonneg_of_ae hFa) _)
      (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hR.le _) (by linarith)) _)
  refine (mul_le_mul h₁ h₂ hBint hAint).trans_eq ?_
  change (∫ x, F x ∂m)^s*(R^u/u)^t*((R^(1-k)/(1-k))^s*(∫ y, G y ∂m)^t) =
    (R/(u^t*(1-k)^s))*(∫ x, F x ∂m)^s*(∫ y, G y ∂m)^t
  rw [← hcoef]
  ring

end
end WindowMerge
