module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Curved

/-- A two-sided Gaussian bound uniform over variances up to Q. This is
valid also for the degenerate conditioned coordinate of variance zero. -/
theorem gaussian_band_tail {μ Q d : ℝ} {v : ℝ≥0} (hQ : 0 < Q)
    (hv : (v : ℝ) ≤ Q) (hd : 0 ≤ d) :
    (gaussianReal μ v).real {x | d ≤ |x - μ|} ≤
      2 * Real.exp (-(d ^ 2) / (2 * Q)) := by
  let t := d / Q
  have t0 : 0 ≤ t := div_nonneg hd hQ.le
  have law : HasLaw (fun x : ℝ => x) (gaussianReal μ v) (gaussianReal μ v) := by simp
  have hU := measure_ge_le_exp_cgf (X := fun x : ℝ => x) (μ + d) t0
    (integrable_exp_mul_gaussianReal (μ := μ) (v := v) t)
  have hL := measure_le_le_exp_cgf (X := fun x : ℝ => x) (μ - d) (neg_nonpos.mpr t0)
    (integrable_exp_mul_gaussianReal (μ := μ) (v := v) (-t))
  rw [cgf_gaussianReal law] at hU hL
  have e : -t * d + Q * t ^ 2 / 2 = -(d ^ 2) / (2 * Q) := by
    dsimp [t]
    field_simp
    ring
  have hloss := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv (sq_nonneg t)) (show 0 ≤ (2 : ℝ) by norm_num)
  have upper : (gaussianReal μ v).real {x | μ + d ≤ x} ≤
      Real.exp (-(d ^ 2) / (2 * Q)) := hU.trans (Real.exp_le_exp.mpr (by linarith only [e, hloss]))
  have lower : (gaussianReal μ v).real {x | x ≤ μ - d} ≤
      Real.exp (-(d ^ 2) / (2 * Q)) := hL.trans (Real.exp_le_exp.mpr
        (by rw [neg_sq]; linarith only [e, hloss]))
  have eq : {x : ℝ | d ≤ |x - μ|} = {x : ℝ | μ + d ≤ x} ∪ {x : ℝ | x ≤ μ - d} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  rw [eq, two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add upper lower)

/-- If the conditional mean lies within the smaller cone, the probability
of a coordinate outside the larger cone is exponentially small. -/
theorem gaussian_cone_tail {ξ μ Q α α' : ℝ} {v : ℝ≥0} (hQ : 0 < Q)
    (hv : (v : ℝ) ≤ Q) (hα : α' ≤ α) (hμ : |μ| ≤ α' * |ξ|) :
    (gaussianReal μ v).real {x | α * |ξ| ≤ |x|} ≤
      2 * Real.exp (-((α - α') * |ξ|) ^ 2 / (2 * Q)) := by
  refine (measureReal_mono ?_).trans (gaussian_band_tail hQ hv (by positivity))
  intro x hx
  have hs := abs_add_le (x - μ) μ
  rw [sub_add_cancel] at hs
  exact (show (α - α') * |ξ| ≤ |x - μ| by
    change α * |ξ| ≤ |x| at hx
    linarith only [hs, hx, hμ])

/-- In the reading estimate the threshold δ is fixed before the variance
goes to zero. Away from this threshold the Gaussian tail absorbs a chosen
linear exponential and any fixed error factor. -/
theorem gaussian_tail_absorbs_exponential {c δ η : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) (hη : 0 < η) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q ≤ Q₀ → ∀ x : ℝ, δ ≤ |x| →
      Real.exp (-(c * x ^ 2) / Q) ≤ η * Real.exp (-B * |x|) := by
  let K := 1 + B + |Real.log η| / δ
  have K0 : 0 < K := by dsimp [K]; positivity
  refine ⟨c * δ / K, by positivity, fun Q hQ hQ₀ x hx => ?_⟩
  have cδ : Q * K ≤ c * δ := (le_div_iff₀ K0).mp hQ₀
  have HK : K ≤ c * |x| / Q := (le_div_iff₀ hQ).mpr
    (by simpa only [mul_comm K Q] using cδ.trans (mul_le_mul_of_nonneg_left hx hc.le))
  have ηlog : (|Real.log η| / δ) * δ ≤ (|Real.log η| / δ) * |x| :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  rw [div_mul_cancel₀ _ hδ.ne'] at ηlog
  have abslog := neg_le_abs (Real.log η)
  have hK := mul_le_mul_of_nonneg_right HK (abs_nonneg x)
  rw [show (c * |x| / Q) * |x| = c * x ^ 2 / Q by
    rw [div_mul_eq_mul_div, mul_assoc, ← sq, sq_abs]] at hK
  rw [← Real.exp_log hη, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [neg_div]
  have bound : B * |x| - Real.log η ≤ c * x ^ 2 / Q := by
    calc
      _ ≤ K * |x| := by
        dsimp [K]
        rw [add_mul, add_mul, one_mul]
        linarith only [ηlog, abslog, abs_nonneg x]
      _ ≤ _ := hK
  linarith only [bound]

end Curved
