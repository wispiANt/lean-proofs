module

import all Mathlib.Basic.Real.Basic
public import Chord.PoissonIntegerEnvelope
public import Chord.PoissonIntensityScaling
public import Chord.PoissonSmallQuotaBenchmark
public import Chord.PoissonSmallQuotaScale
public import Chord.PoissonSmallQuotaSplit

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Chord
open IntensityApproximation

theorem poisson_scaled_bound_small_quota
    {P ν : Measure ℝ} [IsProbabilityMeasure P] {c l b : ℝ} (hc : 1 < c) (hl : 0 < l)
    (hb : b ∈ Ioo 0 1) (hν : Integrable (fun w : ℝ => w) ν)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hP : PoissonSum P 1 ν id)
    (hx : moment ν = c*(b+l)) : P.real (Iic b) < Vinf c l := by
  obtain ⟨Q,hQp,hQ,hP_le⟩ := poisson_cutoff_split_large_marks hν hs hP hb.1
  let := hQp
  let ξ := ν.restrict (Iic b)
  let η := ν.restrict (Ioi b)
  let H := moment η
  let z := moment ξ/b
  have hξ : Integrable (fun w : ℝ => w) ξ := hν.mono_measure Measure.restrict_le_self
  have hsξ : ∀ᵐ w ∂ξ, w ∈ Ioc (0 : ℝ) b :=
    ((ae_restrict_of_ae hs).and (ae_restrict_mem measurableSet_Iic)).mono
      fun _ hw => ⟨hw.1.1,hw.2⟩
  have hH : 0 ≤ H :=
    integral_nonneg_of_ae ((ae_restrict_of_ae hs : ∀ᵐ w ∂η, w ∈ Ioc (0 : ℝ) 1).mono
      fun _ hw => hw.1.le)
  have hx' : moment ν = H+b*z := by
    dsimp only [H,z,ξ,η,moment]
    rw [mul_comm b,div_mul_cancel₀ _ hb.1.ne']
    have he := integral_add_compl (s := Iic b) measurableSet_Iic hν
    rw [compl_Iic] at he
    exact he.symm.trans (add_comm _ _)
  change P.real (Iic b) ≤ Real.exp (-H)*Q.real (Iic b) at hP_le
  apply hP_le.trans_lt
  by_cases hz : 1 < z
  · obtain ⟨R,ζ,hRp,hζ,hsζ,hR,hz',he⟩ := poisson_scale_cutoff hξ hb.1 hsξ hQ
    let := hRp
    have hRstar := poisson_integer_cutoff_le_star hζ hsζ hR (k := 1) (by
      simpa only [Nat.cast_one,hz'] using hz)
    have hR_le : Q.real (Iic b) ≤ max (Real.exp (-(z-1))) (poisCDF 1 z) := by
      simp only [Nat.cast_one,hz',he] at hRstar
      refine hRstar.trans ?_
      obtain ⟨j,hj,hjE⟩ := exists_poissonStar_rank 1 (z-1)
      rw [hjE]
      interval_cases j
      · simpa [poisCDF] using (le_max_left (Real.exp (-(z-1))) (poisCDF 1 z))
      · simpa using (le_max_right (Real.exp (-(z-1))) (poisCDF 1 z))
    refine (mul_le_mul_of_nonneg_left hR_le (Real.exp_pos _).le).trans_lt ?_
    rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
    exact max_lt (poisson_small_quota_first_lt hc.le hl hb hz hx hx')
      (poisson_small_quota_second_lt hc.le hl hb hH hz hx hx')
  · have hQ_le : Q.real (Iic b) ≤ 1 := measureReal_le_one
    have hH' : moment ν-b ≤ H := by
      rw [hx']
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt hz) hb.1.le]
    have hstrict : c*l < H := by
      have ht := mul_pos (sub_pos.mpr hc) hb.1
      rw [hx,mul_add] at hH'
      nlinarith only [hH',ht]
    have hzero : Real.exp (-(c*l)) ≤ Vinf c l := by
      have h := le_ciSup (poisson_benchmark_bddAbove (zero_lt_one.trans hc) hl) 0
      change poisCDF 0 (c*((0 : ℝ)+l)) ≤ Vinf c l at h
      simpa only [poisCDF,zero_add,Finset.sum_range_one,pow_zero,Nat.factorial_zero,
        Nat.cast_one,div_one,mul_one] using h
    exact (mul_le_of_le_one_right (Real.exp_pos _).le hQ_le).trans_lt
      ((Real.exp_lt_exp.mpr (neg_lt_neg hstrict)).trans_le hzero)

end Chord
