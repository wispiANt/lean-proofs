module

public import Chord.RatioKernelChange
public import Chord.RatioEqualKernel
public import Chord.TiltJMonotone

@[expose] public section

open MeasureTheory Set

namespace Chord

noncomputable def kernelDensity {a : ℝ} (ha : 0 < a) (q t : ℝ) : ℝ :=
  Real.exp ((a+q-1)*halfKernelInverse ha t) / halfKernelSlope a (halfKernelInverse ha t)

theorem kernelDensity_pos {a t : ℝ} (ha : 0 < a) (q : ℝ) (ht : 0 < t) :
    0 < kernelDensity ha q t :=
  div_pos (Real.exp_pos _) (halfKernelSlope_pos a (halfKernelInverse_spec ha ht).1)

theorem halfJ_change {a : ℝ} (ha : 0 < a) (d : ℕ) (q v : ℝ) :
    halfJ d a q v = v*(∫ t in Ioi (0 : ℝ), kernelDensity ha q t/(1+v*t)^(d+1)) := by
  rw [halfJ,← integral_const_mul]
  have h := integral_halfKernel_change ha (fun s => v*Real.exp ((a+q-1)*s))
    (fun t => 1/(1+v*t)^(d+1))
  convert h using 1 <;> apply setIntegral_congr_fun measurableSet_Ioi <;> intro t _ <;>
    simp only [kernelDensity,div_eq_mul_inv,one_mul] <;> ring

theorem halfKernelInverse_strictMonoOn {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (halfKernelInverse ha) (Ioi 0) := by
  intro t ht u hu htu
  have ht' := halfKernelInverse_spec ha ht
  have hu' := halfKernelInverse_spec ha hu
  by_contra! h
  have hh := (halfKernel_strictMonoOn a).monotoneOn hu'.1.le ht'.1.le h
  rw [hu'.2,ht'.2] at hh
  exact htu.not_ge hh

noncomputable def facingDistance {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (t : ℝ) : ℝ :=
  halfKernelInverse (sub_pos.mpr hm₁) t+halfKernelInverse hm₀ t

theorem facingDistance_strictMonoOn {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) :
    StrictMonoOn (facingDistance hm₀ hm₁) (Ioi 0) := fun _ ht _ hu h =>
  add_lt_add (halfKernelInverse_strictMonoOn (sub_pos.mpr hm₁) ht hu h)
    (halfKernelInverse_strictMonoOn hm₀ ht hu h)

private theorem halfKernelSlope_eq_integrand_pos (m s : ℝ) :
    halfKernelSlope (1-m) s = AnalyticKernel.integrand m s := by
  unfold halfKernelSlope AnalyticKernel.integrand
  rw [mul_sub,mul_one,mul_sub,mul_one,← Real.exp_add,← Real.exp_add]
  rw [show (1-m)*s+-s = -m*s by ring,show -m*s+s = (1-m)*s by ring]

private theorem halfKernelSlope_eq_integrand_neg (m s : ℝ) :
    halfKernelSlope m s = -AnalyticKernel.integrand m (-s) := by
  unfold halfKernelSlope AnalyticKernel.integrand
  rw [show -m*(-s) = m*s by ring]
  ring

theorem kernelDensity_log_ratio {m δ t : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (ht : 0 < t) :
    let S := facingDistance hm₀ hm₁ t
    Real.log (kernelDensity (sub_pos.mpr hm₁) (1-δ) t/kernelDensity hm₀ δ t) =
      logSplitSkew m S+((2-m)/3-δ)*S := by
  let s := halfKernelInverse (sub_pos.mpr hm₁) t
  let r := halfKernelInverse hm₀ t
  let S := facingDistance hm₀ hm₁ t
  have hs : 0 < s := (halfKernelInverse_spec (sub_pos.mpr hm₁) ht).1
  have hr : 0 < r := (halfKernelInverse_spec hm₀ ht).1
  have hg : AnalyticKernel.g m s = AnalyticKernel.g m (-r) := by
    rw [← halfKernel_eq_g_pos,← halfKernel_eq_g_neg,
      (halfKernelInverse_spec (sub_pos.mpr hm₁) ht).2,(halfKernelInverse_spec hm₀ ht).2]
  have hS : S = s-(-r) := by dsimp only [S,facingDistance,s,r]; ring
  have hpos : 0 < S := add_pos hs hr
  have hφs : kernelDensity (sub_pos.mpr hm₁) (1-δ) t =
      Real.exp ((1-m-δ)*s)/|AnalyticKernel.integrand m s| := by
    have h := halfKernelSlope_pos (1-m) hs
    rw [halfKernelSlope_eq_integrand_pos] at h
    change Real.exp (((1-m)+(1-δ)-1)*s)/halfKernelSlope (1-m) s = _
    rw [halfKernelSlope_eq_integrand_pos,abs_of_pos h, show (1-m)+(1-δ)-1 = 1-m-δ by ring]
  have hφr : kernelDensity hm₀ δ t =
      Real.exp ((1-m-δ)*(-r))/|AnalyticKernel.integrand m (-r)| := by
    have h := halfKernelSlope_pos m hr
    rw [halfKernelSlope_eq_integrand_neg,neg_pos] at h
    change Real.exp ((m+δ-1)*r)/halfKernelSlope m r = _
    rw [halfKernelSlope_eq_integrand_neg,abs_of_neg h,
      show (m+δ-1)*r = (1-m-δ)*(-r) by ring]
  change Real.log _ = logSplitSkew m S+((2-m)/3-δ)*S
  rw [hφs,hφr,density_ratio_equal_kernel hm₀ hm₁ hs (neg_neg_of_pos hr) hg,← hS]
  have hN := splitExponential_pos hm₀ hm₁ (neg_ne_zero.mpr hpos.ne')
  have hM := splitExponential_pos hm₀ hm₁ hpos.ne'
  rw [Real.log_div (mul_pos (Real.exp_pos _) hM).ne' hN.ne',
    Real.log_mul (Real.exp_pos _).ne' hM.ne',Real.log_exp,logSplitSkew]
  ring

end Chord
