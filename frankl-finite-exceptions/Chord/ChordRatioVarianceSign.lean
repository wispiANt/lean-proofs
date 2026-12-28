module

public import Chord.ChordStrictVarianceSign
public import Chord.RatioVarianceMonotone

@[expose] public section

/-! The strict sign of the variance derivative at a sufficiently
large deficit, in the coordinate shared by the half-line kernels. -/

open Set MeasureTheory

namespace Chord

theorem continuousOn_kernelDensity {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ContinuousOn (kernelDensity ha q) (Ioi 0) := by
  let x := halfKernelInverse ha
  have hx : ContinuousOn x (Ioi 0) := continuousOn_halfKernelInverse ha
  have h₀ : Continuous (fun z => Real.exp ((a+q-1)*z)) := by fun_prop
  have h₁ : Continuous (halfKernelSlope a) := by unfold halfKernelSlope; fun_prop
  exact (h₀.comp_continuousOn hx).div (h₁.comp_continuousOn hx)
    (fun t ht => (halfKernelSlope_pos a (halfKernelInverse_spec ha ht).1).ne')

theorem strictMonoOn_commonTau {v : ℝ} (hv : 0 ≤ v) :
    StrictMonoOn (fun t : ℝ => t/(1+v*t)) (Ioi 0) := by
  intro x hx y hy hxy
  have h₁ : 0 < 1+v*x := by have hx' := (mem_Ioi.mp hx).le; positivity
  have h₂ : 0 < 1+v*y := by have hy' := (mem_Ioi.mp hy).le; positivity
  apply (div_lt_div_iff₀ h₁ h₂).mpr
  nlinarith only [hxy]

theorem common_tau_integrable {v : ℝ} (hv : 0 < v) {F : ℝ → ℝ}
    (hF : IntegrableOn F (Ioi 0)) :
    IntegrableOn (fun t => (t/(1+v*t))*F t) (Ioi 0) := by
  apply (hF.norm.const_mul v⁻¹).mono'
  · have hτ : Measurable (fun t : ℝ => t/(1+v*t)) := by fun_prop
    exact hτ.aestronglyMeasurable.mul hF.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
    have ht' := (mem_Ioi.mp ht).le
    have hP : 0 < 1+v*t := by positivity
    rw [norm_mul,Real.norm_of_nonneg (div_nonneg ht' hP.le)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (div_le_iff₀ hP).mpr
    rw [mul_add,mul_one,← mul_assoc,inv_mul_cancel₀ hv.ne',one_mul]
    linarith only [inv_pos.mpr hv]

theorem common_tau_signed_integral_oriented_lt_zero {d : ℕ} {m δ v L sign : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1/2) (hv : 0 < v)
    (hmono : StrictAntiOn (fun t => sign * (kernelDensity (show 0 < 1-m by linarith only [hm₁]) (1-δ) t /
      kernelDensity hm₀ δ t-L)) (Ioi 0))
    (hp : 1-m+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*(1-m))
    (hn : m+δ-1 < ((d+1 : ℕ) : ℝ)*m)
    (hlevel : halfJ d (1-m) (1-δ) v/halfJ d m δ v = L) :
    let hm' : 0 < 1-m := by linarith only [hm₁]
    let F (t : ℝ) := ratioWeight d v t*(kernelDensity hm' (1-δ) t-L*kernelDensity hm₀ δ t)
    sign*(∫ t in Ioi (0 : ℝ), (t/(1+v*t))*F t) < 0 := by
  intro hm' F
  let P := kernelDensity hm' (1-δ)
  let N := kernelDensity hm₀ δ
  let W := ratioWeight d v
  let q (t : ℝ) := P t/N t-L
  have hI₀ := kernelDensity_weight_integrable hm' hv hp
  have hI₁ := kernelDensity_weight_integrable hm₀ hv hn
  have hI : IntegrableOn F (Ioi 0) := by
    apply ((hI₀.sub (hI₁.const_mul L)) : Integrable _ _).congr
    exact Filter.Eventually.of_forall (fun t => by
      change W t*P t-L*(W t*N t) = W t*(P t-L*N t)
      ring)
  have hP : ∀ t ∈ Ioi (0 : ℝ), 0 < W t*N t := by
    intro t ht
    have ht' := (mem_Ioi.mp ht).le
    refine mul_pos ?_ (kernelDensity_pos hm₀ δ ht)
    unfold W ratioWeight
    positivity
  have hqc : ContinuousOn q (Ioi 0) := by
    have hN (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : N t ≠ 0 := (kernelDensity_pos hm₀ δ ht).ne'
    exact ((continuousOn_kernelDensity hm' (1-δ)).div (continuousOn_kernelDensity hm₀ δ) hN).sub
      continuousOn_const
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : W t*N t*q t = F t := by
    unfold q F
    change W t*N t*(P t/N t-L) = W t*(P t-L*N t)
    have hN : N t ≠ 0 := (kernelDensity_pos hm₀ δ ht).ne'
    rw [mul_sub,mul_assoc (W t) (N t),mul_comm (N t) (P t/N t),div_mul_cancel₀ _ hN]
    ring
  have hI' : IntegrableOn (fun t => W t*N t*q t) (Ioi 0) :=
    hI.congr_fun (fun t ht => (he t ht).symm) measurableSet_Ioi
  have h0 : ∫ t in Ioi (0 : ℝ), F t = 0 := by
    have hDen := halfJ_pos hm₀.le hv hn
    have hLevel := (div_eq_iff hDen.ne').mp hlevel
    rw [halfJ_eq_weighted_density hm',halfJ_eq_weighted_density hm₀] at hLevel
    change (∫ t in Ioi (0 : ℝ), W t*(P t-L*N t)) = 0
    have hSplit (t : ℝ) : W t*(P t-L*N t) = W t*P t-L*(W t*N t) := by ring
    simp_rw [hSplit]
    rw [integral_sub hI₀ (hI₁.const_mul L),integral_const_mul]
    change v*(∫ t in Ioi (0 : ℝ), W t*P t) = L*(v*(∫ t in Ioi (0 : ℝ), W t*N t)) at hLevel
    apply (mul_right_inj' hv.ne').mp
    linear_combination hLevel
  have h0' : ∫ t in Ioi (0 : ℝ), W t*N t*q t = 0 :=
    (setIntegral_congr_fun measurableSet_Ioi he).trans h0
  have hEq (t : ℝ) : W t*N t*(sign*q t) = sign*(W t*N t*q t) := by ring
  have hIS : IntegrableOn (fun t => W t*N t*(sign*q t)) (Ioi 0) :=
    (hI'.const_mul sign).congr (ae_of_all _ (fun t => (hEq t).symm))
  have hZero : ∫ t in Ioi (0 : ℝ), W t*N t*(sign*q t) = 0 := by
    simp_rw [hEq]
    rw [integral_const_mul,h0',mul_zero]
  have h := integral_mul_lt_zero_of_antitone_residual hP hmono (hqc.const_mul sign)
    (strictMonoOn_commonTau hv.le) hIS (common_tau_integrable hv hIS) hZero
  have hPoint (t : ℝ) (ht : t ∈ Ioi 0) :
      t/(1+v*t)*(W t*N t*(sign*q t)) = sign*(t/(1+v*t)*F t) := by rw [hEq,he t ht]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hPoint,integral_const_mul] at h
  exact h

theorem common_tau_signed_integral_lt_zero {d : ℕ} {m δ v L : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1/2) (hv : 0 < v) (hδ : 1-m ≤ δ)
    (hp : 1-m+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*(1-m))
    (hn : m+δ-1 < ((d+1 : ℕ) : ℝ)*m)
    (hlevel : halfJ d (1-m) (1-δ) v/halfJ d m δ v = L) :
    let hm' : 0 < 1-m := by linarith only [hm₁]
    let F (t : ℝ) := ratioWeight d v t*(kernelDensity hm' (1-δ) t-L*kernelDensity hm₀ δ t)
    ∫ t in Ioi (0 : ℝ), (t/(1+v*t))*F t < 0 := by
  have h := common_tau_signed_integral_oriented_lt_zero (sign := 1) hm₀ hm₁ hv ?_ hp hn hlevel
  · simpa only [one_mul] using h
  · intro s hs t ht hst
    simp only [one_mul]
    exact sub_lt_sub_right (kernelDensity_ratio_strictAnti_low_mean hm₀ hm₁ hδ hs ht hst) L

end Chord
