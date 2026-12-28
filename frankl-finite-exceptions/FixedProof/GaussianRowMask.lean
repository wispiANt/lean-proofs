module

public import FixedProof.GaussianReading
public import FixedProof.GaussianTail
public import Mathlib.Probability.HasLaw

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace Curved

set_option maxHeartbeats 700000 in
/-- The distinguished-row mask loses at most one quarter of its prescribed
Gaussian correction. The variance threshold is chosen after the cone,
the clipping threshold and the weight cap, uniformly over the row score. -/
theorem gaussian_row_mask {J : Type*} [Fintype J]
    {α α' δ D C : ℝ} (gap : α' < α) (hδ : 0 < δ) (hD : 0 ≤ D) (hC : 0 < C) :
    ∃ Q₀ > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {Q x φ G : ℝ}, 0 < Q → Q ≤ Q₀ → δ ≤ |x| → 0 ≤ φ →
      ∀ (X : J → Ω → ℝ) (μ : J → ℝ) (v : J → ℝ≥0),
      (∀ j, HasLaw (X j) (gaussianReal (μ j) (v j)) P) → (∀ j, Measurable (X j)) →
      (∀ j, (v j : ℝ) ≤ Q) → (∀ j, |μ j| ≤ α' * |x|) →
      ∀ (W mask : Ω → ℝ), Measurable mask → Integrable W P →
      (∀ ω, 0 ≤ W ω ∧ W ω ≤ C * φ) →
      (∀ ω, 0 ≤ mask ω ∧ mask ω ≤ 1) →
      (∀ ω, (∀ j, |X j ω| < α * |x|) → mask ω = 1) →
      G ≤ ∫ ω, W ω ∂P →
      G - φ * (Real.exp (-(D * √(1 + x ^ 2)) / 2) / 4) ≤ ∫ ω, W ω * mask ω ∂P := by
  let c := (α - α') ^ 2 / 2
  let N : ℝ := Fintype.card J
  let η := Real.exp (-D / 2) / (8 * C * (N + 1))
  have cpos : 0 < c := by dsimp [c]; positivity
  have ηpos : 0 < η := by dsimp [η, N]; positivity
  obtain ⟨Q₀, hQ₀, tail⟩ := gaussian_tail_absorbs_exponential cpos hδ ηpos
    (B := D / 2) (by positivity)
  refine ⟨Q₀, hQ₀, ?_⟩
  intro Ω _ P _ Q x φ G hQ hxQ hx hφ X μ v law xm hv hμ W mask
    meas intW cap mask01 on lower
  let s := {z : ℝ | α * |x| ≤ |z|}
  let bad := ⋃ j, X j ⁻¹' s
  have sm : MeasurableSet s := measurableSet_le measurable_const (by fun_prop)
  have bm : MeasurableSet bad := MeasurableSet.iUnion fun j =>
    (xm j) sm
  have prob (j : J) :
      P.real (X j ⁻¹' s) ≤ 2 * Real.exp (-(c * x ^ 2) / Q) := by
    have m : P (X j ⁻¹' s) = gaussianReal (μ j) (v j) s := by
      rw [← (law j).map_eq, Measure.map_apply_of_aemeasurable (law j).aemeasurable sm]
    unfold Measure.real
    rw [m]
    have q := gaussian_cone_tail hQ (hv j) gap.le (hμ j)
    have e : -((α - α') * |x|) ^ 2 / (2 * Q) = -(c * x ^ 2) / Q := by
      dsimp [c]
      rw [mul_pow, sq_abs]
      ring
    rwa [e] at q
  have bound : P.real bad ≤ N * (2 * Real.exp (-(c * x ^ 2) / Q)) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    exact (sum_le_sum fun j _ => prob j).trans_eq (by rw [sum_const, nsmul_eq_mul]; rfl)
  have root : √(1 + x ^ 2) ≤ 1 + |x| := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_abs x, abs_nonneg x]⟩
  have factor : C * (N * (2 * η * Real.exp (-(D / 2) * |x|))) ≤
      Real.exp (-(D * √(1 + x ^ 2)) / 2) / 4 := by
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have NN : N / (N + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have e : C * (N * (2 * η * Real.exp (-(D / 2) * |x|))) =
        (N / (N + 1)) * (Real.exp (-(D * (1 + |x|)) / 2) / 4) := by
      dsimp [η]
      rw [show -(D * (1 + |x|)) / 2 = -D / 2 + -(D / 2) * |x| by ring, Real.exp_add]
      field_simp
      ring
    rw [e, ← one_mul (Real.exp (-(D * √(1 + x ^ 2)) / 2) / 4)]
    exact mul_le_mul NN (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left root hD])) (by norm_num)) (by positivity) (by norm_num)
  have loss : C * φ * P.real bad ≤ φ * (Real.exp (-(D * √(1 + x ^ 2)) / 2) / 4) := by
    have prob' := bound.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (tail Q hQ hxQ x hx) (by norm_num : 0 ≤ (2 : ℝ)))
      (by dsimp [N]; positivity))
    calc
      _ ≤ C * φ * (N * (2 * η * Real.exp (-(D / 2) * |x|))) :=
        mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using prob') (mul_nonneg hC.le hφ)
      _ = φ * (C * (N * (2 * η * Real.exp (-(D / 2) * |x|)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left factor hφ
  have q := masked_weight_lower P bm W mask meas intW cap mask01 ?_ lower
  · exact (sub_le_sub_left loss G).trans q
  · intro ω hω
    apply on
    intro j
    by_contra! hj
    exact hω (mem_iUnion.mpr ⟨j, hj⟩)

end Curved
