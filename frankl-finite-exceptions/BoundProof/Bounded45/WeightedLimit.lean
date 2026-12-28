module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! Continuous Laplace kernels for the finite weighted measures of §6. -/

open Filter MeasureTheory
open scoped Topology

namespace Bounded45

/-- The Laplace exponent integrand against weighted intensity. Its value at
zero is the contribution of an atom of weighted mass that becomes drift. -/
noncomputable def laplaceKernel (a w : ℝ) : ℝ :=
  if w = 0 then a else (1 - Real.exp (-a * w)) / w

theorem continuous_laplaceKernel (a : ℝ) : Continuous (laplaceKernel a) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst w
    rw [continuousAt_iff_punctured_nhds]
    have h : HasDerivAt (fun x : ℝ => 1 - Real.exp (-a * x)) a 0 := by
      have hmul : HasDerivAt (fun x : ℝ => -a * x) (-a) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-a)
      have he := (Real.hasDerivAt_exp (-a * 0)).comp 0 hmul
      have hExp : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (-a) 0 := by
        simpa [Function.comp_def] using he
      simpa using hExp.const_sub 1
    rw [show laplaceKernel a 0 = a by simp [laplaceKernel]]
    apply h.tendsto_slope_zero.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with x hx
    have hx' : x ≠ 0 := hx
    simp [laplaceKernel, hx', smul_eq_mul, div_eq_mul_inv, mul_comm]
  · have hw₀ : ∀ᶠ x in 𝓝 w, x ≠ 0 :=
      IsOpen.mem_nhds isOpen_ne (show w ∈ {x : ℝ | x ≠ 0} from hw)
    have hcont : ContinuousAt (fun x : ℝ => (1 - Real.exp (-a * x)) / x) w := by
      exact (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.div
        continuous_id.continuousAt hw
    rw [ContinuousAt, show laplaceKernel a w = (1 - Real.exp (-a * w)) / w by simp [laplaceKernel, hw]]
    apply hcont.congr'
    filter_upwards [hw₀] with x hx
    simp [laplaceKernel, hx]

/-- The weighted intensities in the second limit live in this compact family
of finite measures, even if the unweighted intensities have unbounded mass. -/
theorem weightedMeasure_clusterPoint {ι : Type*} {l : Filter ι}
    {μ : ι → FiniteMeasure (Set.Icc (0 : ℝ) 1)} {C : NNReal}
    (h : ∃ᶠ i in l, (μ i).mass ≤ C) :
    ∃ ν : FiniteMeasure (Set.Icc (0 : ℝ) 1), ν.mass ≤ C ∧ MapClusterPt ν l μ :=
  IsCompact.exists_mapClusterPt_of_frequently
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace (Set.Icc (0 : ℝ) 1) C) h

/-- Integrals of the extended kernel converge under weak convergence of finite
weighted measures on the closed unit interval. -/
theorem tendsto_laplaceKernel {ι : Type*} {l : Filter ι}
    {μ : ι → FiniteMeasure (Set.Icc (0 : ℝ) 1)} {ν : FiniteMeasure (Set.Icc (0 : ℝ) 1)}
    (h : Tendsto μ l (𝓝 ν)) (a : ℝ) :
    Tendsto (fun i => ∫ w, laplaceKernel a (w : ℝ) ∂(μ i : Measure (Set.Icc (0 : ℝ) 1))) l
      (𝓝 (∫ w, laplaceKernel a (w : ℝ) ∂(ν : Measure (Set.Icc (0 : ℝ) 1)))) := by
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun w => laplaceKernel a (w : ℝ), (continuous_laplaceKernel a).comp continuous_subtype_val⟩
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h) (BoundedContinuousFunction.mkOfCompact f)

/-- Chebyshev bounds the total weighted intensity from a positive lower-tail
bound and the two compound Poisson moment estimates. -/
theorem weightedMass_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c x lam v : ℝ} (hc : 1 < c) (hx : 0 ≤ x) (hlam : 0 ≤ lam) (hv : 0 < v)
    (hL2 : MemLp (fun z : ℝ => z) 2 μ)
    (hmean : (∫ z, z ∂μ) = c * x)
    (hvar : ProbabilityTheory.variance (fun z : ℝ => z) μ ≤ c * x)
    (htail : v ≤ μ.real (Set.Iic (x - lam))) :
    x ≤ c / (v * (c - 1) ^ 2) := by
  by_cases hz : x = 0
  · rw [hz]
    positivity
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
  have hgap : 0 < (c - 1) * x := mul_pos (sub_pos.mpr hc) hx'
  have hsub : Set.Iic (x - lam) ⊆ {z | (c - 1) * x ≤ |z - (∫ y, y ∂μ)|} := by
    intro z hz'
    have hz'' : z ≤ x - lam := hz'
    change (c - 1) * x ≤ |z - (∫ y, y ∂μ)|
    rw [hmean]
    have hleft : 0 ≤ c * x - z := by nlinarith
    rw [abs_sub_comm, abs_of_nonneg hleft]
    nlinarith
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hL2 hgap
  have hvle : v ≤ (c * x) / ((c - 1) * x) ^ 2 := by
    calc
      v ≤ μ.real (Set.Iic (x - lam)) := htail
      _ ≤ μ.real {z | (c - 1) * x ≤ |z - (∫ y, y ∂μ)|} := measureReal_mono hsub
      _ ≤ ProbabilityTheory.variance (fun z : ℝ => z) μ / ((c - 1) * x) ^ 2 := by
        have hcheb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
        rw [ENNReal.toReal_ofReal
          (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _))] at hcheb'
        exact hcheb'
      _ ≤ c * x / ((c - 1) * x) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
  rw [le_div_iff₀ (sq_pos_of_pos hgap)] at hvle
  have hcancel : (x * (v * (c - 1) ^ 2)) * x ≤ c * x := by
    convert hvle using 1
    ring
  exact (le_div_iff₀ (mul_pos hv (sq_pos_of_pos (sub_pos.mpr hc)))).2
    (le_of_mul_le_mul_right hcancel hx')

end Bounded45
