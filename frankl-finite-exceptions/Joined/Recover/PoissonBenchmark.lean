module

public import Joined.TestTransfer

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Diffuse Finset
open scoped Topology NNReal

namespace Window.Recover

private theorem single_poisson_centered (r : ℝ≥0) (b : ℝ) :
    (poissonGaussianTest (fun _ : Fin 1 => r) (fun _ => b) 0 : Measure ℝ) =
      centeredPoisson r b := by
  have hc : centeredPoissonSum (fun _ : Fin 1 => r) (fun _ => b) = centeredPoisson r b := by
    unfold centeredPoissonSum
    simp only [Fin.sum_univ_one]
    exact (measurePreserving_eval (fun _ : Fin 1 => centeredPoisson r b) 0).map_eq
  change ((centeredPoissonSum (fun _ : Fin 1 => r) (fun _ => b)).prod
      (gaussianReal 0 0)).map (fun p => p.1+p.2) = _
  rw [hc,gaussianReal_zero_var,Measure.prod_dirac,Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

/-- The fixed-width Poisson benchmarks in (7.3) tend to one half as the
pure-width index grows. -/
theorem poisson_benchmark_limit {lam₀ : ℝ} (hlam : 0 < lam₀) :
    Tendsto (fun K : ℕ => (poissonMeasure (⟨(K : ℝ)+lam₀,by positivity⟩ : ℝ≥0)).real
      (Set.Iic K)) atTop (𝓝 (1/2)) := by
  let r (K : ℕ) : ℝ≥0 := ⟨(K : ℝ)+lam₀,by positivity⟩
  let b (K : ℕ) := (Real.sqrt (r K : ℝ))⁻¹
  let P (K : ℕ) := poissonGaussianTest (fun _ : Fin 1 => r K) (fun _ => b K) 0
  have hr (K : ℕ) : 0 < (r K : ℝ) := by change 0 < (K : ℝ)+lam₀; positivity
  have hb (K : ℕ) : 0 < b K := inv_pos.mpr (Real.sqrt_pos.mpr (hr K))
  have hrTop : Tendsto (fun K : ℕ => (r K : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hb₀ : Tendsto b atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hrTop)
  have hp : Tendsto P atTop (𝓝 (⟨gaussianReal 0 1,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    refine poissonGaussianTest_tendsto (ι := fun _ => Fin 1) (fun K _ => r K)
      (fun K _ => b K) (fun _ => 0) b ?_ (fun K => (hb K).le) ?_ hb₀
    · intro K
      simp only [NNReal.coe_zero,Fin.sum_univ_one,zero_add,b,inv_pow,
        Real.sq_sqrt (hr K).le,mul_inv_cancel₀ (hr K).ne']
    · intro K _
      exact abs_of_pos (hb K) |>.le
  let cut (K : ℕ) := -lam₀*b K
  have hCut : Tendsto cut atTop (𝓝 0) := by simpa [cut] using hb₀.const_mul (-lam₀)
  have hP := testLaw_actual_cut_tendsto (model := P) (actual := P) cut hp
    (fun _ => by simp) hCut
  refine hP.congr' (Eventually.of_forall fun K => ?_)
  rw [cdf_eq_real]
  change (P K : Measure ℝ).real (Set.Iic (cut K)) = _
  change (poissonGaussianTest (fun _ : Fin 1 => r K) (fun _ => b K) 0 : Measure ℝ).real
    (Set.Iic (cut K)) = _
  rw [single_poisson_centered,centeredPoisson,Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.map_apply (by fun_prop) (measurableSet_Iic.preimage (by fun_prop))]
  have hSet : (fun N : ℕ => (N : ℝ)) ⁻¹'
      ((fun x : ℝ => b K*x+ -(b K*(r K : ℝ))) ⁻¹' Set.Iic (cut K)) = Set.Iic K := by
    ext N
    change b K*(N : ℝ)+ -(b K*(r K : ℝ)) ≤ -lam₀*b K ↔ N ≤ K
    have he : b K*(N : ℝ)+ -(b K*(r K : ℝ)) = b K*((N : ℝ)-K)-lam₀*b K := by
      change b K*(N : ℝ)+ -(b K*((K : ℝ)+lam₀)) = _
      ring
    rw [he,sub_le_iff_le_add,show -lam₀*b K+lam₀*b K = 0 by ring, show (0 : ℝ)=b K*0 by ring, mul_le_mul_iff_of_pos_left (hb K), sub_nonpos]
    exact_mod_cast (Iff.rfl : N ≤ K ↔ N ≤ K)
  rw [hSet]
  rfl

end Window.Recover
