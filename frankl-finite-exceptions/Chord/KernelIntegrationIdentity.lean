module

public import Chord.AnalyticKernel
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory Set

namespace Chord.AnalyticKernel

noncomputable def kernelRatio (m s : ℝ) : ℝ := g m s / integrand m s

noncomputable def logKernelSlope (m s : ℝ) : ℝ := 1-m+1/(Real.exp s-1)

theorem integrand_ne_zero (m : ℝ) {s : ℝ} (hs : s ≠ 0) : integrand m s ≠ 0 := by
  unfold integrand
  have h : Real.exp s ≠ 1 := fun he => hs (Real.exp_injective (he.trans Real.exp_zero.symm))
  exact mul_ne_zero (Real.exp_pos _).ne' (sub_ne_zero.mpr h)

theorem hasDerivAt_integrand_factor (m : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (integrand m) (integrand m s*logKernelSlope m s) s := by
  have h₁ := ((hasDerivAt_id s).const_mul (-m)).exp
  have h₂ := (Real.hasDerivAt_exp s).sub_const 1
  convert h₁.mul h₂ using 1
  · rfl
  · unfold integrand logKernelSlope
    have hy : Real.exp s-1 ≠ 0 := by
      exact sub_ne_zero.mpr (fun he => hs (Real.exp_injective (he.trans Real.exp_zero.symm)))
    simp only [id_eq]
    field_simp
    ring

theorem hasDerivAt_kernelRatio (m : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (kernelRatio m) (1-kernelRatio m s*logKernelSlope m s) s := by
  convert (hasDerivAt_g m s).div (hasDerivAt_integrand_factor m hs) (integrand_ne_zero m hs) using 1
  · rfl
  · unfold kernelRatio
    field_simp [integrand_ne_zero m hs]

theorem hasDerivAt_weighted_kernelRatio {m δ s w φ' : ℝ} {T φ : ℝ → ℝ}
    (hs : s ≠ 0) (hφ : HasDerivAt φ φ' s)
    (hT : HasDerivAt T ((1-m-δ)*T s - (w/g m s)*integrand m s*T s) s) :
    HasDerivAt (fun t => kernelRatio m t*φ t*T t)
      (T s*(φ s*(1-kernelRatio m s*(δ+1/(Real.exp s-1))-w)+kernelRatio m s*φ')) s := by
  convert ((hasDerivAt_kernelRatio m hs).mul hφ).mul hT using 1
  unfold kernelRatio logKernelSlope
  simp only [Pi.mul_apply]
  have hy := sub_ne_zero.mpr (fun he => hs (Real.exp_injective (he.trans Real.exp_zero.symm)))
  field_simp [hy,(g_pos m hs).ne',(integrand_ne_zero m hs)]
  ring

end Chord.AnalyticKernel
