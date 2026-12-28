module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Joined.PoissonSlope

@[expose] public section

/-! The one-sided threshold derivative and the constraints on a
maximizing law in §5.1. -/

open Set Filter
open scoped Topology

noncomputable section

namespace Diffuse

def poissonThresholdEnvelope (d : ℝ) : ℝ := max (Real.exp (-d)) (1/2)

def poissonSlopeLo (d : ℝ) : ℝ := if d < Real.log 2 then Real.exp (-d) else 0

def poissonSlopeHi (d : ℝ) : ℝ := if d ≤ Real.log 2 then Real.exp (-d) else 0

private theorem exp_neg_log_two : Real.exp (-Real.log 2) = 1/2 := by
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

theorem poissonThresholdEnvelope_deriv_right (d m : ℝ) :
    HasDerivWithinAt (fun t => poissonThresholdEnvelope (d+t*m))
      (max (-poissonSlopeLo d*m) (-poissonSlopeHi d*m)) (Ici 0) 0 := by
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-(d+t*m))) (-Real.exp (-d)*m) 0 := by
    have h₁ : HasDerivAt (fun t : ℝ => d+t*m) m 0 := by
      simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const m |>.const_add d)
    have h₂ : HasDerivAt (fun t : ℝ => -(d+t*m)) (-m) 0 := h₁.neg
    simpa [mul_comm] using h₂.exp
  have ht : Tendsto (fun t : ℝ => d+t*m) (𝓝[Ici (0:ℝ)] 0) (𝓝 d) := by
    have hc : Continuous (fun t : ℝ => d+t*m) := by fun_prop
    simpa only [zero_mul,add_zero] using
      (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hconst : HasDerivWithinAt (fun _ : ℝ => (1/2 : ℝ)) 0 (Ici 0) 0 :=
    hasDerivWithinAt_const _ _ _
  rcases lt_trichotomy d (Real.log 2) with h|rfl|h
  · rw [poissonSlopeLo,poissonSlopeHi,ite_eq_left h,ite_eq_left h.le,max_self]
    apply hE.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [ht.eventually (gt_mem_nhds h)] with t ht'
    have hh := Real.exp_le_exp.mpr (neg_le_neg ht'.le)
    rw [exp_neg_log_two] at hh
    exact max_eq_left hh
  · have hLo : poissonSlopeLo (Real.log 2) = 0 := by simp [poissonSlopeLo]
    have hHi : poissonSlopeHi (Real.log 2) = 1/2 := by simp [poissonSlopeHi,exp_neg_log_two]
    rw [hLo,hHi,neg_zero,zero_mul]
    rcases le_total 0 m with hm|hm
    · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hm)]
      refine hconst.congr_of_mem ?_ self_mem_Ici
      intro t ht
      have hh : Real.exp (-(Real.log 2+t*m)) ≤ 1/2 := by
        rw [← exp_neg_log_two]
        exact Real.exp_le_exp.mpr (by linarith [mul_nonneg ht hm])
      exact max_eq_right hh
    · rw [max_eq_right (mul_nonneg_of_nonpos_of_nonpos (by norm_num) hm)]
      rw [exp_neg_log_two] at hE
      refine hE.hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici
      intro t ht
      have hh : 1/2 ≤ Real.exp (-(Real.log 2+t*m)) := by
        rw [← exp_neg_log_two]
        exact Real.exp_le_exp.mpr (by linarith [mul_nonpos_of_nonneg_of_nonpos ht hm])
      exact max_eq_left hh
  · rw [poissonSlopeLo,poissonSlopeHi,ite_eq_right (not_lt_of_ge h.le),ite_eq_right (not_le_of_gt h),
      neg_zero,zero_mul,max_self]
    apply hconst.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [ht.eventually (lt_mem_nhds h)] with t ht'
    have hh := Real.exp_le_exp.mpr (neg_le_neg ht'.le)
    rw [exp_neg_log_two] at hh
    exact max_eq_right hh

/-- The tilted derivative balance at zero forces the range of the
threshold, the supporting slope, and the total squared-jump mass. -/
theorem poisson_attainment_parameters (d p L V : ℝ)
    (hd : 0 < d) (hp : poissonThresholdEnvelope d ≤ p) (hV : 0 ≤ V)
    (hs : L ∈ Icc (poissonSlopeLo d) (poissonSlopeHi d))
    (hm : d*p ≤ L*V) :
    d ≤ Real.log 2 ∧ 0 < L ∧ L ≤ Real.exp (-d) ∧ Real.exp (-d) ≤ p ∧ d ≤ V := by
  have hp₀ : 0 < p := (by norm_num : (0:ℝ) < 1/2).trans_le ((le_max_right _ _).trans hp)
  have hp₁ : Real.exp (-d) ≤ p := (le_max_left _ _).trans hp
  have hL : 0 < L := pos_of_mul_pos_left ((mul_pos hd hp₀).trans_le hm) hV
  have hd' : d ≤ Real.log 2 := by
    by_contra h
    have := hs.2
    rw [poissonSlopeHi,ite_eq_right h] at this
    exact not_le_of_gt hL this
  have hL₁ : L ≤ Real.exp (-d) := by simpa [poissonSlopeHi,hd'] using hs.2
  have h := hm.trans (mul_le_mul_of_nonneg_right (hL₁.trans hp₁) hV)
  exact ⟨hd',hL,hL₁,hp₁,(mul_le_mul_iff_right₀ hp₀).mp (by linarith only [h, mul_comm d p, mul_comm V p])⟩

end Diffuse
