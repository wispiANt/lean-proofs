module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section

/-!
# The Poisson–Gaussian test in §6.2

The cell intensities may vary with the row and the number of cells. The
normalization is expressed as total variance one, so the marks in this file
are the paper's cell marks divided by its scale `P`.
-/

open MeasureTheory ProbabilityTheory Filter Complex
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

noncomputable section

namespace Diffuse

def centeredPoisson (rate : ℝ≥0) (b : ℝ) : Measure ℝ :=
  (Po(ℝ, rate)).map (fun x => b * x + -(b * rate))

instance centeredPoisson_isProbabilityMeasure (rate : ℝ≥0) (b : ℝ) : IsProbabilityMeasure (centeredPoisson rate b) :=
  by unfold centeredPoisson; infer_instance

private theorem charFun_centeredPoisson (rate : ℝ≥0) (b t : ℝ) :
    charFun (centeredPoisson rate b) t =
      exp ((rate : ℝ) * (exp ((b * t : ℝ) * I) - 1 - (b * t : ℝ) * I)) := by
  rw [centeredPoisson, show (fun x : ℝ => b * x + -(b * rate)) =
      (· + -(b * rate)) ∘ (b * ·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    charFun_map_add_const, charFun_map_mul, charFun_map_cast_poissonMeasure,
    ← Complex.exp_add]
  congr 1
  simp only [Real.inner_apply, ofReal_mul, ofReal_neg]
  ring

def centeredPoissonSum {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (b : ι → ℝ) :
    Measure ℝ :=
  (Measure.pi (fun i => centeredPoisson (rate i) (b i))).map (fun x => ∑ i, x i)

instance centeredPoissonSum_isProbabilityMeasure {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (b : ι → ℝ) :
    IsProbabilityMeasure (centeredPoissonSum rate b) :=
  by unfold centeredPoissonSum; infer_instance

/-- The distribution of the weighted sum of independent centered Poisson
variables plus an independent centered Gaussian with variance `v`. -/
def poissonGaussianTest {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (b : ι → ℝ) (v : ℝ≥0) :
    ProbabilityMeasure ℝ :=
  ⟨((centeredPoissonSum rate b).prod (gaussianReal 0 v)).map (fun p => p.1 + p.2),
    inferInstance⟩

private theorem charFun_poissonGaussianTest {ι : Type*} [Fintype ι]
    (rate : ι → ℝ≥0) (b : ι → ℝ) (v : ℝ≥0) (t : ℝ) :
    charFun (poissonGaussianTest rate b v : Measure ℝ) t =
      exp ((∑ i, (rate i : ℝ) * (exp ((b i * t : ℝ) * I) - 1 - (b i * t : ℝ) * I))
        - (v : ℝ) * (t : ℂ) ^ 2 / 2) := by
  change charFun (((centeredPoissonSum rate b).prod (gaussianReal 0 v)).map
    (fun p => p.1 + p.2)) t = _
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, centeredPoissonSum,
    charFun_map_sum_pi_eq_prod, Finset.prod_apply, charFun_gaussianReal]
  simp only [charFun_centeredPoisson, ← Complex.exp_sum, ← Complex.exp_add,
    ofReal_zero, mul_zero, zero_mul, sub_eq_add_neg]
  norm_cast
  rw [zero_add]

private theorem exp_imaginary_quadratic_bound (u : ℝ) (hu : |u| ≤ 1) :
    ‖exp ((u : ℂ) * I) - 1 - (u : ℂ) * I + (u : ℂ) ^ 2 / 2‖ ≤ |u| ^ 3 := by
  let z : ℂ := (u : ℂ) * I
  have hz : ‖z‖ = |u| := by simp [z, Real.norm_eq_abs]
  have h := Complex.exp_bound (hz.symm ▸ hu) (n := 3) (by decide)
  have hpoly : (∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)) =
      1 + (u : ℂ) * I - (u : ℂ) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, z, mul_pow, I_sq]
    ring
  rw [hpoly, hz] at h
  have herr : exp ((u : ℂ) * I) - 1 - (u : ℂ) * I + (u : ℂ) ^ 2 / 2 =
      exp z - (1 + (u : ℂ) * I - (u : ℂ) ^ 2 / 2) := by dsimp [z]; ring
  rw [herr]
  refine h.trans ?_
  norm_num [Nat.factorial_succ]
  nlinarith [pow_nonneg (abs_nonneg u) 3]


/-- The exponent remainder for a normalized Poisson–Gaussian test. -/
theorem poissonGaussian_exponent_error {ι : Type*} [Fintype ι]
    (rate : ι → ℝ≥0) (b : ι → ℝ) (v : ℝ≥0) (t ε : ℝ)
    (hvar : (v : ℝ) + ∑ i, (rate i : ℝ) * (b i) ^ 2 = 1)
    (hε : 0 ≤ ε) (hb : ∀ i, |b i| ≤ ε) (ht : |t| * ε ≤ 1) :
    ‖(∑ i, (rate i : ℝ) * (exp ((b i * t : ℝ) * I) - 1 - (b i * t : ℝ) * I)) -
      (v : ℝ) * (t : ℂ) ^ 2 / 2 + (t : ℂ) ^ 2 / 2‖ ≤ |t| ^ 3 * ε := by
  have hidentity :
      (∑ i, (rate i : ℝ) * (exp ((b i * t : ℝ) * I) - 1 - (b i * t : ℝ) * I)) -
        (v : ℝ) * (t : ℂ) ^ 2 / 2 + (t : ℂ) ^ 2 / 2 =
      ∑ i, (rate i : ℝ) * (exp ((b i * t : ℝ) * I) - 1 - (b i * t : ℝ) * I +
        ((b i * t : ℝ) : ℂ) ^ 2 / 2) := by
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hvar
    push_cast at hc ⊢
    simp only [mul_add, Finset.sum_add_distrib]
    have hs : (∑ i, ((rate i : ℝ) : ℂ) * (b i : ℂ) ^ 2) * ((t : ℂ) ^ 2 / 2) =
        ∑ i, ((rate i : ℝ) : ℂ) * (((b i : ℂ) * t) ^ 2 / 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [← hs]
    linear_combination -(↑t ^ 2 / 2) * hc
  rw [hidentity]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, (rate i : ℝ) * ((b i) ^ 2 * (|t| ^ 3 * ε)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_of_nonneg (show 0 ≤ (rate i : ℝ) from (rate i).2)]
      apply mul_le_mul_of_nonneg_left _ (rate i).2
      have hi : |b i * t| ≤ 1 := by
        rw [abs_mul, mul_comm]
        exact (mul_le_mul_of_nonneg_left (hb i) (abs_nonneg t)).trans ht
      apply (exp_imaginary_quadratic_bound _ hi).trans
      rw [abs_mul, mul_pow, pow_succ |b i| 2, sq_abs]
      calc
        _ ≤ ((b i) ^ 2 * ε) * |t| ^ 3 := by gcongr; exact hb i
        _ = _ := by ring
    _ = (∑ i, (rate i : ℝ) * (b i) ^ 2) * (|t| ^ 3 * ε) := by
      simp only [Finset.sum_mul, mul_assoc]
    _ ≤ _ := by
      exact mul_le_of_le_one_left (by positivity) (by linarith [show 0 ≤ (v : ℝ) from v.2])

/-- The normalized tests converge weakly to the standard Gaussian when the
largest normalized Poisson mark tends to zero. -/
theorem poissonGaussianTest_tendsto
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (rate : ∀ n, ι n → ℝ≥0)
    (b : ∀ n, ι n → ℝ) (v : ℕ → ℝ≥0) (ε : ℕ → ℝ)
    (hvar : ∀ n, (v n : ℝ) + ∑ i, (rate n i : ℝ) * (b n i) ^ 2 = 1)
    (hε : ∀ n, 0 ≤ ε n) (hb : ∀ n i, |b n i| ≤ ε n)
    (hsmall : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => poissonGaussianTest (rate n) (b n) (v n)) atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  let exponent (n : ℕ) : ℂ :=
    (∑ i, (rate n i : ℝ) * (exp ((b n i * t : ℝ) * I) - 1 - (b n i * t : ℝ) * I)) -
      (v n : ℝ) * (t : ℂ) ^ 2 / 2
  have hfreq : Tendsto (fun n => |t| * ε n) atTop (𝓝 0) := by
    simpa using hsmall.const_mul |t|
  have hbound : ∀ᶠ n in atTop, ‖exponent n - (-(t : ℂ) ^ 2 / 2)‖ ≤ |t| ^ 3 * ε n := by
    filter_upwards [hfreq.eventually (gt_mem_nhds zero_lt_one)] with n hn
    convert poissonGaussian_exponent_error (rate n) (b n) (v n) t (ε n)
      (hvar n) (hε n) (hb n) hn.le using 2; ring
  have hnorm : Tendsto (fun n => ‖exponent n - (-(t : ℂ) ^ 2 / 2)‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound (by
      simpa using hsmall.const_mul (|t| ^ 3))
  have he : Tendsto exponent atTop (𝓝 (-(t : ℂ) ^ 2 / 2)) := tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  change Tendsto (fun n => charFun (poissonGaussianTest (rate n) (b n) (v n) : Measure ℝ) t)
    atTop (𝓝 (charFun (gaussianReal 0 1) t))
  simpa [charFun_poissonGaussianTest, charFun_gaussianReal, exponent, Function.comp_def, neg_div]
    using (Complex.continuous_exp.tendsto _).comp he

theorem gaussianReal_Iic_zero : (gaussianReal 0 1 (Set.Iic 0)).toReal = 1 / 2 := by
  let μ := gaussianReal 0 1
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have hsym : μ (Set.Iic 0) = μ (Set.Ici 0) := by
    have h := gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rw [neg_zero] at h
    change μ.map (fun x => -x) = μ at h
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iic 0 = Set.Ici 0 := by ext x; simp
    have hmap := congrArg (fun m : Measure ℝ => m (Set.Iic 0)) h
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic, hpre] at hmap
    exact hmap.symm
  have hpoint : μ (Set.Ici 0) = μ (Set.Ioi 0) := by
    have heq : Set.Ici (0 : ℝ) = Set.Ioi 0 ∪ {0} := by
      ext x
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
      constructor
      · intro hx
        exact (lt_or_eq_of_le hx).imp_right Eq.symm
      · rintro (hx | rfl)
        · exact hx.le
        · exact le_rfl
    rw [heq]
    apply le_antisymm
    · simpa using (measure_union_le (μ := μ) (Set.Ioi (0 : ℝ)) {0})
    · exact measure_mono Set.subset_union_left
  have hsplit : μ (Set.Iic 0) + μ (Set.Ioi 0) = 1 := by
    rw [← measure_union (Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx hy)
      measurableSet_Ioi]
    simp
  rw [← hpoint, ← hsym] at hsplit
  have hreal := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
  change (μ (Set.Iic 0)).toReal = _
  linarith


/-- A weakly Gaussian test assigns asymptotic mass one half to the nonpositive side. -/
theorem testLaw_nonpositive_tendsto {μ : ℕ → ProbabilityMeasure ℝ}
    (hμ : Tendsto μ atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))) :
    Tendsto (fun n => ((μ n : Measure ℝ) (Set.Iic 0)).toReal) atTop (𝓝 (1 / 2)) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ (E := Set.Iic (0 : ℝ))
    (show gaussianReal 0 1 (frontier (Set.Iic 0)) = 0 by simp)
  have hfinite : gaussianReal 0 1 (Set.Iic 0) ≠ ∞ := measure_ne_top _ _
  simpa [gaussianReal_Iic_zero, Function.comp_def] using (ENNReal.tendsto_toReal hfinite).comp h

end Diffuse
