module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Joined.ExponentEnvelope
public import Joined.TestLaw

@[expose] public section

/-! Finite jump grid realization of (5.1). -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

namespace Diffuse

private theorem centeredPoisson_mgf (rate : ℝ≥0) (b t : ℝ) :
    mgf id (centeredPoisson rate b) t =
      Real.exp ((rate : ℝ) * (Real.exp (t * b) - 1 - t * b)) := by
  unfold mgf centeredPoisson
  rw [integral_map (by fun_prop) (by fun_prop)]
  rw [integral_map (by fun_prop) (by fun_prop), integral_poissonMeasure]
  let a := (rate : ℝ) * Real.exp (t * b)
  let c := Real.exp (-(rate : ℝ)) * Real.exp (-(t * (b * rate)))
  have h (n : ℕ) :
      (Real.exp (-(rate : ℝ)) * (rate : ℝ) ^ n / n.factorial) •
        Real.exp (t * (b * (n : ℝ) + -(b * rate))) =
        c * (a ^ n / n.factorial) := by
    rw [smul_eq_mul]
    have harg : t * (b * (n : ℝ) + -(b * rate)) = (n : ℝ) * (t * b) + -(t * (b * rate)) := by ring
    rw [harg, Real.exp_add, Real.exp_nat_mul]
    dsimp [a, c]
    rw [mul_pow]
    ring
  simp_rw [id_eq, h]
  rw [tsum_mul_left]
  have he := (NormedSpace.expSeries_div_hasSum_exp a).tsum_eq
  rw [← Real.exp_eq_exp_ℝ] at he
  rw [he]
  dsimp [c, a]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem centeredPoissonSum_mgf {ι : Type*} [Fintype ι]
    (rate : ι → ℝ≥0) (b : ι → ℝ) (t : ℝ) :
    mgf id (centeredPoissonSum rate b) t =
      Real.exp (∑ i, (rate i : ℝ) * (Real.exp (t * b i) - 1 - t * b i)) := by
  unfold mgf centeredPoissonSum
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [id_eq, mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun (_ : ι) (x : ℝ) => Real.exp (t * x))]
  change (∏ i, mgf id (centeredPoisson (rate i) (b i)) t) = _
  simp_rw [centeredPoisson_mgf]

private theorem poissonGaussianTest_mgf {ι : Type*} [Fintype ι]
    (rate : ι → ℝ≥0) (b : ι → ℝ) (v : ℝ≥0) (t : ℝ) :
    mgf id (poissonGaussianTest rate b v : Measure ℝ) t =
      Real.exp ((v : ℝ) * t ^ 2 / 2 +
        ∑ i, (rate i : ℝ) * (Real.exp (t * b i) - 1 - t * b i)) := by
  change (∫ x : ℝ, Real.exp (t * id x) ∂((centeredPoissonSum rate b).prod
    (gaussianReal 0 v)).map (fun p => p.1 + p.2)) = _
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [id_eq, mul_add, Real.exp_add]
  rw [integral_prod_mul (fun x : ℝ => Real.exp (t * x)) (fun x : ℝ => Real.exp (t * x))]
  change mgf id (centeredPoissonSum rate b) t * mgf id (gaussianReal 0 v) t = _
  rw [centeredPoissonSum_mgf, mgf_id_gaussianReal, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The finite squared-jump measure for a Gaussian variance and a finite
grid of marked Poisson intensities. -/
def poissonGridMeasure {ι : Type*} [Fintype ι]
    (rate : ι → ℝ≥0) (b : ι → ℝ) (v : ℝ≥0) : Measure ℝ :=
  (v : ℝ≥0∞) • Measure.dirac 0 +
    ∑ i, ENNReal.ofReal ((rate i : ℝ) * (b i) ^ 2) • Measure.dirac (b i)

theorem poissonGridMeasure_exponent {ι : Type*} [Fintype ι]
    (rate : ι → ℝ≥0) (b : ι → ℝ) (v : ℝ≥0) (t : ℝ) :
    poissonExponent (poissonGridMeasure rate b v) t =
      (v : ℝ) * t ^ 2 / 2 + ∑ i, (rate i : ℝ) * (Real.exp (t * b i) - 1 - t * b i) := by
  let f (w : ℝ) := ∫ y in (0 : ℝ)..1, (1 - y) * Real.exp (t * y * w)
  have hm : Measurable f := by
    have hf : Continuous (fun p : ℝ × ℝ => (1 - p.2) * Real.exp (t * p.2 * p.1)) := by
      fun_prop
    rw [show f = fun w => ∫ y in Set.Ioc (0 : ℝ) 1, (1 - y) * Real.exp (t * y * w) by
      funext w; exact intervalIntegral.integral_of_le (by norm_num)]
    exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 1))).measurable
  have hf0 : f 0 = 1 / 2 := by
    unfold f
    simp only [mul_zero, Real.exp_zero, mul_one]
    change (∫ y : ℝ in (0 : ℝ)..1, (fun _ : ℝ => 1) y - id y) = 1 / 2
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const]
    change (1 - 0) * 1 - (∫ y : ℝ in (0 : ℝ)..1, y) = 1 / 2
    rw [integral_id]
    norm_num
  have hf_exp (w : ℝ) : (t * w) ^ 2 * f w = Real.exp (t * w) - 1 - t * w := by
    simpa [f, mul_right_comm t] using exp_remainder_integral (t * w)
  have hI₁ (i : ι) : Integrable f
      (ENNReal.ofReal ((rate i : ℝ) * (b i) ^ 2) • Measure.dirac (b i)) :=
    (integrable_dirac (by simp) : Integrable f (Measure.dirac _)).smul_measure ENNReal.ofReal_ne_top
  have hI₀ : Integrable f ((v : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp) : Integrable f (Measure.dirac _)).smul_measure ENNReal.coe_ne_top
  change t ^ 2 * (∫ w, f w ∂poissonGridMeasure rate b v) = _
  rw [poissonGridMeasure, integral_add_measure hI₀ (integrable_finsetSum_measure.mpr fun i _ => hI₁ i),
    integral_finsetSum_measure (fun i _ => hI₁ i)]
  have hnonneg (i : ι) : 0 ≤ (rate i : ℝ) * (b i) ^ 2 := by positivity
  simp_rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.coe_toReal, hf0, ENNReal.toReal_ofReal (hnonneg _),
    mul_add, mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro i _
    rw [← hf_exp]
    ring

/-- The independent finite Poisson–Gaussian model has the required law
for the corresponding squared-jump grid. -/
theorem poissonGrid_isJumpLaw {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0)
    (b : ι → ℝ) (v : ℝ≥0) :
    IsJumpLaw (poissonGridMeasure rate b v) (poissonGaussianTest rate b v : Measure ℝ) := by
  intro t
  have hmgf := poissonGaussianTest_mgf rate b v t
  have hpos : 0 < mgf id (poissonGaussianTest rate b v : Measure ℝ) t := hmgf ▸ Real.exp_pos _
  refine ⟨mgf_pos_iff.mp hpos, ?_⟩
  rw [poissonGridMeasure_exponent]
  exact hmgf

end Diffuse
