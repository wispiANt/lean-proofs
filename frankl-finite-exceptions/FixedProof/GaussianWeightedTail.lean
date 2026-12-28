module

public import FixedProof.GaussianTail
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal

namespace Curved

set_option maxHeartbeats 700000 in
/-- The Gaussian displacement tail absorbs the exponential growth in
the cross-row penalty of Proposition 63. -/
theorem gaussian_exponential_on_tail {μ Q d B s : ℝ} {v : ℝ≥0}
    (hv : (v : ℝ) ≤ Q) (hB : 0 ≤ B) (hs : B ≤ s) :
    (∫ x in {x : ℝ | d ≤ |x - μ|}, Real.exp (B * |x|) ∂gaussianReal μ v) ≤
      2 * Real.exp (B * |μ| - (s - B) * d + Q * s ^ 2 / 2) := by
  let P := gaussianReal μ v
  let U := {x : ℝ | d ≤ |x - μ|}
  let K := B * |μ| - (s - B) * d
  let f := fun x => Real.exp (s * (x - μ))
  let g := fun x => Real.exp (-s * (x - μ))
  have um : MeasurableSet U := measurableSet_le measurable_const (by fun_prop)
  have if' : Integrable f P := by
    have eq (x : ℝ) : f x = Real.exp (-(s * μ)) * Real.exp (s * x) := by
      dsimp [f]
      rw [mul_sub, sub_eq_neg_add, Real.exp_add]
    exact (integrable_exp_mul_gaussianReal (μ := μ) (v := v) s).const_mul
      (Real.exp (-(s * μ))) |>.congr (Filter.Eventually.of_forall fun x => (eq x).symm)
  have ig' : Integrable g P := by
    have eq (x : ℝ) : g x = Real.exp (s * μ) * Real.exp (-s * x) := by
      dsimp [g]
      rw [show -s * (x - μ) = s * μ + -s * x by ring, Real.exp_add]
    exact (integrable_exp_mul_gaussianReal (μ := μ) (v := v) (-s)).const_mul
      (Real.exp (s * μ)) |>.congr (Filter.Eventually.of_forall fun x => (eq x).symm)
  let bound := fun x => Real.exp K * (f x + g x)
  have intBound : Integrable bound P := (if'.add ig').const_mul _
  have hpt (x : ℝ) : U.indicator (fun z => Real.exp (B * |z|)) x ≤ bound x := by
    by_cases hu : x ∈ U
    · rw [indicator_of_mem hu]
      have tri := abs_add_le (x - μ) μ
      rw [sub_add_cancel] at tri
      have hu' : d ≤ |x - μ| := hu
      have b := mul_le_mul_of_nonneg_left tri hB
      have h := mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr hs)
      have scalar : B * |x| ≤ K + s * |x - μ| := by
        dsimp [K]
        linarith only [b, h]
      apply (Real.exp_le_exp.mpr scalar).trans
      rw [Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have e : Real.exp (s * |x - μ|) = f x ∨ Real.exp (s * |x - μ|) = g x := by
        rcases le_total (0 : ℝ) (x - μ) with hx | hx
        · left
          rw [abs_of_nonneg hx]
        · right
          rw [abs_of_nonpos hx]
          dsimp [g]
          ring_nf
      rcases e with e | e
      · rw [e]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [e]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [indicator_of_notMem hu]
      dsimp [bound, f, g]
      positivity
  have boundInt : (∫ x, bound x ∂P) = 2 * Real.exp (K + (v : ℝ) * s ^ 2 / 2) := by
    have law : HasLaw (fun x : ℝ => x) (gaussianReal μ v) P := by simp [P]
    have E (t : ℝ) : (∫ x, Real.exp (t * (x - μ)) ∂P) = Real.exp ((v : ℝ) * t ^ 2 / 2) := by
      simp_rw [mul_sub, sub_eq_neg_add, Real.exp_add]
      rw [integral_const_mul, ← mgf, mgf_gaussianReal law, ← Real.exp_add]
      congr 1
      ring
    dsimp [bound]
    rw [integral_const_mul, integral_add if' ig']
    change Real.exp K * ((∫ x, Real.exp (s * (x - μ)) ∂P) +
      (∫ x, Real.exp (-s * (x - μ)) ∂P)) = _
    rw [E s, E (-s), neg_sq, ← two_mul, mul_left_comm, ← Real.exp_add]
  have mono := integral_mono_of_nonneg (f := U.indicator (fun z => Real.exp (B * |z|)))
    (by filter_upwards [] with x; exact indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) intBound
    (Filter.Eventually.of_forall hpt)
  rw [integral_indicator um, boundInt] at mono
  exact mono.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_right hv (sq_nonneg s)
      dsimp [K]
      linarith only [h])) (by norm_num))

set_option maxHeartbeats 600000 in
/-- The cross-row cone forces displacement on both the clipping scale
and the distinguished row's score scale. The small-variance threshold
can be chosen uniformly to pay both exponential factors. -/
theorem gaussian_cross_exponential_tail {c δ η M B H : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hη : 0 < η) (hM : 0 ≤ M) (hB : 0 ≤ B) (hH : 0 ≤ H) :
    ∃ Q₀ > 0, ∀ {μ ξ Q : ℝ} {v : ℝ≥0}, 0 < Q → Q ≤ Q₀ →
      (v : ℝ) ≤ Q → |μ| ≤ M * |ξ| →
      (∫ x in {x : ℝ | c * max δ |ξ| ≤ |x - μ|}, Real.exp (B * |x|) ∂gaussianReal μ v) ≤
        η * Real.exp (-H * |ξ|) := by
  have hB' : 0 ≤ B * (M + c) + H := by positivity
  obtain ⟨Q₁, Q1, H1⟩ := gaussian_tail_absorbs_exponential (c := c ^ 2 / 2)
    (by positivity) hδ (η := η / 2) (by positivity) hB'
  let Q₀ := min Q₁ (c * δ / (B + 1))
  refine ⟨Q₀, lt_min Q1 (by positivity), ?_⟩
  intro μ ξ Q v hQ hQ0 hv hμ
  let z := max δ |ξ|
  let d := c * z
  have hzd : δ ≤ z := le_max_left _ _
  have hzξ : |ξ| ≤ z := le_max_right _ _
  have hD : Q * (B + 1) ≤ d := by
    have a := (le_div_iff₀ (by positivity : 0 < B + 1)).mp
      (hQ0.trans (min_le_right _ _))
    exact a.trans (mul_le_mul_of_nonneg_left hzd hc.le)
  have Bs : B ≤ d / Q := by
    apply (le_div_iff₀ hQ).mpr
    linarith only [hD, hQ]
  have h := gaussian_exponential_on_tail (μ := μ) (d := d) hv hB Bs
  have e : B * |μ| - (d / Q - B) * d + Q * (d / Q) ^ 2 / 2 =
      B * (|μ| + d) - d ^ 2 / (2 * Q) := by
    field_simp
    ring
  rw [e] at h
  have μz : |μ| ≤ M * z := hμ.trans (mul_le_mul_of_nonneg_left hzξ hM)
  have expEq : B * (|μ| + d) - d ^ 2 / (2 * Q) ≤
      B * (M + c) * z + -(c ^ 2 / 2 * z ^ 2) / Q := by
    have G := mul_le_mul_of_nonneg_left μz hB
    dsimp [d] at G ⊢
    rw [mul_pow, show -(c ^ 2 / 2 * z ^ 2) / Q = -(c ^ 2 * z ^ 2 / (2 * Q)) by ring]
    linarith only [G]
  have t := H1 Q hQ (hQ0.trans (min_le_left _ _)) z (by
    rw [abs_of_nonneg (hδ.le.trans hzd)]
    exact hzd)
  rw [abs_of_nonneg (hδ.le.trans hzd)] at t
  calc
    _ ≤ 2 * (Real.exp (B * (M + c) * z) * Real.exp (-(c ^ 2 / 2 * z ^ 2) / Q)) :=
      h.trans (by rw [← Real.exp_add]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr expEq) (by norm_num))
    _ ≤ 2 * (Real.exp (B * (M + c) * z) *
        (η / 2 * Real.exp (-(B * (M + c) + H) * z))) := by gcongr
    _ = η * (Real.exp (B * (M + c) * z) * Real.exp (-(B * (M + c) + H) * z)) := by ring
    _ = η * Real.exp (-H * z) := by
      rw [← Real.exp_add]
      rw [show B * (M + c) * z + -(B * (M + c) + H) * z = -H * z by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hzξ (neg_nonpos.mpr hH))) hη.le

end Curved
