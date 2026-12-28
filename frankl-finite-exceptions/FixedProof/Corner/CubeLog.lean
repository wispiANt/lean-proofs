module

public import FixedProof.Corner.CubeKern
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

/-! Theorem 8 (b), second part. The sums `Ln M n q = ∑_{k<n} (R k q - R k (1-q))` are bounded by
`|log (1-q) - log q|` and tend to `log (1-q) - log q`. -/
open MeasureTheory Set Filter Critical
open scoped Topology
namespace Corner.Cube
noncomputable section
variable {q : ℝ} {M k n : ℕ}

def half (M : ℕ) (q z : ℝ) : ℝ :=
  Real.log (q+(1-q)*z) - ∑ j ∈ Finset.range M, (z/(q+(1-q)*z))^(j+1)/((j:ℝ)+1)

theorem half_deriv (hq : 0 < q) (hq1 : q < 1) {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    HasDerivAt (half M q) (ker M 0 q z/(1-z) - 1/(1-z)) z := by
  have X0 := base_pos hq hq1 hz.le
  have dX : HasDerivAt (fun z => q+(1-q)*z) (1-q) z := by
    simpa using ((hasDerivAt_id z).const_mul (1-q)).const_add q
  have dA : HasDerivAt (fun z => z/(q+(1-q)*z)) (q/(q+(1-q)*z)^2) z := by
    refine ((hasDerivAt_id z).fun_div dX X0.ne').congr_deriv ?_
    simp only [id]; congr 1; ring
  have dS : HasDerivAt (fun z => ∑ j ∈ Finset.range M, (z/(q+(1-q)*z))^(j+1)/((j:ℝ)+1))
      (∑ j ∈ Finset.range M, (z/(q+(1-q)*z))^j*(q/(q+(1-q)*z)^2)) z := by
    refine HasDerivAt.fun_sum fun j _ => ((dA.fun_pow (j+1)).div_const _).congr_deriv ?_
    have : (j:ℝ)+1 ≠ 0 := by positivity
    rw [add_tsub_cancel_right]; push_cast; field_simp
  refine ((dX.log X0.ne').sub dS).congr_deriv ?_
  unfold ker
  obtain ⟨X, hX⟩ : ∃ X, X = q+(1-q)*z := ⟨_, rfl⟩
  have hz1' : 1-z ≠ 0 := by linarith [hz1] |> fun h : 0 < 1-z => h.ne'
  have A1 : 1 - z/X = q*(1-z)/X := by rw [← hX] at X0; field_simp; rw [hX]; ring
  have A2 : z/X ≠ 1 := by
    intro h; rw [h, sub_self] at A1
    rw [← hX] at X0
    have : 0 < q*(1-z)/X := div_pos (mul_pos hq (by linarith)) X0
    linarith
  rw [← Finset.sum_mul, ← hX, geom_sum_eq A2]
  rw [← hX] at X0
  have X1 := X0.ne'
  have A3 : z/X - 1 = -(q*(1-z)/X) := by linarith
  rw [A3, div_pow, zero_add, pow_succ]
  have := hq.ne'
  have XM := (pow_pos X0 M).ne'
  field_simp
  have e : (1-q)*(1-z) = 1-X := by rw [hX]; ring
  linear_combination X^M*X^(M+1)*e

theorem half_cont (hq : 0 < q) (hq1 : q < 1) : ContinuousOn (half M q) (Icc 0 1) := by
  have h0 : ∀ z ∈ Icc (0:ℝ) 1, q+(1-q)*z ≠ 0 := fun z hz => (base_pos hq hq1 hz.1).ne'
  have A : ContinuousOn (fun z => z/(q+(1-q)*z)) (Icc 0 1) := quot_cont (by fun_prop) (by fun_prop) h0
  exact (ContinuousOn.log (by fun_prop) h0).sub (continuousOn_finsetSum _ fun j _ => (A.pow _).div_const _)

theorem half_zero (q : ℝ) : half M q 0 = Real.log q := by
  have : ∀ j : ℕ, (0/(q+(1-q)*0))^(j+1)/((j:ℝ)+1) = 0 := fun j => by rw [zero_div, zero_pow (by omega), zero_div]
  unfold half
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_const_zero, mul_zero, add_zero, sub_zero]

theorem half_one (q : ℝ) : half M q 1 = half M 1 1 := by
  unfold half; rw [show q+(1-q)*1 = 1 by ring, show (1:ℝ)+(1-1)*1 = 1 by ring]

/-- `∑_k z^k` times the difference of the kernels for `k = 0`. -/
def gap (M : ℕ) (q z : ℝ) : ℝ := (ker M 0 q z - ker M 0 (1-q) z)/(1-z)

theorem gap_nonneg (hq : 0 < q) (hq2 : q ≤ 1/2) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) : 0 ≤ gap M q z := by
  have X0 := base_pos hq (by linarith) hz
  refine div_nonneg (sub_nonneg.mpr ?_) (by linarith)
  unfold ker
  refine div_le_div_of_nonneg_left (by positivity) (pow_pos X0 _) (pow_le_pow_left₀ X0.le ?_ _)
  nlinarith

theorem gap_deriv (hq : 0 < q) (hq1 : q < 1) {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    HasDerivAt (fun z => half M q z - half M (1-q) z) (gap M q z) z := by
  refine ((half_deriv hq hq1 hz hz1).sub (half_deriv (by linarith) (by linarith) hz hz1)).congr_deriv ?_
  unfold gap; ring

theorem gap_int (hq : 0 < q) (hq2 : q ≤ 1/2) :
    IntervalIntegrable (gap M q) volume 0 1 ∧ ∫ z in (0:ℝ)..1, gap M q z = Real.log (1-q) - Real.log q := by
  have hq1 : q < 1 := by linarith
  have c := (half_cont (M := M) hq hq1).sub (half_cont (M := M) (q := 1-q) (by linarith) (by linarith))
  have i : IntervalIntegrable (gap M q) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.integrableOn_deriv_of_nonneg c (fun z hz => gap_deriv hq hq1 hz.1 hz.2)
      fun z hz => gap_nonneg hq hq2 hz.1.le hz.2
  refine ⟨i, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one c (fun z hz => gap_deriv hq hq1 hz.1 hz.2) i]
  simp only [Pi.sub_apply]
  rw [half_one, half_one (1-q), half_zero, half_zero]; ring

theorem Ln_eq (hq : 0 < q) (hq1 : q < 1) : Ln M n q = ∫ z in (0:ℝ)..1, (1-z^n)*gap M q z := by
  have hp : 0 < 1-q := by linarith
  have e : Ln M n q = ∫ z in (0:ℝ)..1, ∑ k ∈ Finset.range n, (ker M k q z - ker M k (1-q) z) := by
    unfold Ln R
    rw [intervalIntegral.integral_finsetSum fun k _ => (ker_int hq hq1).sub (ker_int hp (by linarith))]
    exact Finset.sum_congr rfl fun k _ => (intervalIntegral.integral_sub (ker_int hq hq1) (ker_int hp (by linarith))).symm
  rw [e]
  refine intervalIntegral.integral_congr_ae ?_
  have : ∀ᵐ z : ℝ, z ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [this] with z hne hz
  rw [uIoc_of_le zero_le_one] at hz
  have z1 : 1-z ≠ 0 := sub_ne_zero.mpr hne.symm
  have : ∀ k, ker M k q z - ker M k (1-q) z = z^k * (ker M 0 q z - ker M 0 (1-q) z) := fun k => by
    unfold ker; rw [pow_add, zero_add]; ring
  rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.sum_mul, geom_sum_eq hne, gap]
  have : z-1 ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  ring

theorem Ln_bound_half (hq : 0 < q) (hq2 : q ≤ 1/2) :
    |Ln M n q| ≤ |Real.log (1-q) - Real.log q| ∧
    Tendsto (fun n => Ln M n q) atTop (𝓝 (Real.log (1-q) - Real.log q)) := by
  have hq1 : q < 1 := by linarith
  obtain ⟨i,e⟩ := gap_int (M := M) hq hq2
  have ae1 : ∀ᵐ z : ℝ, z ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton _)
  have bd (n : ℕ) : ∀ᵐ z : ℝ, z ∈ uIoc (0:ℝ) 1 → ‖(1-z^n)*gap M q z‖ ≤ gap M q z := by
    filter_upwards [ae1] with z hne hz
    rw [uIoc_of_le zero_le_one] at hz
    have g := gap_nonneg (M := M) hq hq2 hz.1.le (lt_of_le_of_ne hz.2 hne)
    have h1 : z^n ≤ 1 := pow_le_one₀ hz.1.le hz.2
    have h2 : 0 ≤ z^n := pow_nonneg hz.1.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) g)]
    exact mul_le_of_le_one_left g (by linarith)
  constructor
  · rw [Ln_eq hq hq1, ← e]
    have := intervalIntegral.norm_integral_le_of_norm_le (f := fun z => (1-z^n)*gap M q z) (μ := volume) zero_le_one ?_ i
    · exact this.trans (le_abs_self _)
    filter_upwards [bd n] with z hz h
    exact hz (by rwa [uIoc_of_le zero_le_one])
  · rw [← e]
    simp only [Ln_eq hq hq1]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (gap M q) ?_ (.of_forall bd) i ?_
    · refine .of_forall fun n => ?_
      exact ((by fun_prop : Continuous fun z : ℝ => 1-z^n).aestronglyMeasurable).mul
        (intervalIntegrable_iff.mp i).aestronglyMeasurable
    · filter_upwards [ae1] with z hne hz
      rw [uIoc_of_le zero_le_one] at hz
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hz.1.le (lt_of_le_of_ne hz.2 hne))
      simpa using (this.const_sub 1).mul_const (gap M q z)

theorem Ln_bound (hq : 0 < q) (hq1 : q < 1) :
    |Ln M n q| ≤ |Real.log (1-q) - Real.log q| ∧
    Tendsto (fun n => Ln M n q) atTop (𝓝 (Real.log (1-q) - Real.log q)) := by
  rcases le_total q (1/2) with h | h
  · exact Ln_bound_half hq h
  · have s (n) : Ln M n q = -Ln M n (1-q) := by
      unfold Ln; rw [← Finset.sum_neg_distrib, sub_sub_cancel]; simp
    obtain ⟨h1,h2⟩ := Ln_bound_half (M := M) (n := n) (q := 1-q) (by linarith) (by linarith)
    rw [sub_sub_cancel] at h1 h2
    refine ⟨by rwa [s, abs_neg, abs_sub_comm (Real.log (1-q))], ?_⟩
    simp only [s]
    simpa using h2.neg
end
end Corner.Cube
