module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Joined.GaussianIntegral
public import Joined.PairDefinitions

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Window.Pairs

noncomputable section

/-- §32.1 for the two-row weight. The second integral uses the normal kernel
of the contrast at first-row score x. The variance can be zero. -/
theorem gaussian_pair_marginals (a d : ℝ) (v : ℝ≥0)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (hd : 0 < d) (hB : 0 < pairDenominator a d v) :
    (∫ t, contrastWeight a d v t ∂gaussianReal 0 (contrastVariance a v).toNNReal) = 1 ∧
    ∀ x : ℝ,
      (∫ t, contrastWeight a d v t
        ∂gaussianReal ((1 + a) * x) ((1 - a ^ 2) * (v : ℝ)).toNNReal) =
      Real.sqrt (1 + d * (v : ℝ)) * Real.exp (-(d * x ^ 2) / 2) := by
  let B := pairDenominator a d v
  let w := contrastVariance a v
  let u : ℝ := (1 - a ^ 2) * (v : ℝ)
  have hBne : B ≠ 0 := ne_of_gt hB
  have hw : 0 ≤ w := by dsimp [w, contrastVariance]; positivity
  have hu : 0 ≤ u := by
    apply mul_nonneg _ v.coe_nonneg
    nlinarith [mul_nonneg ha (sub_nonneg.mpr ha₁)]
  have hq : 0 ≤ d / B := div_nonneg hd.le hB.le
  have hrw : (↑w.toNNReal : ℝ) = w := Real.coe_toNNReal _ hw
  have hru : (↑u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu
  have hF : contrastWeight a d v =
      fun t => Real.sqrt (1 + d * w / B) * Real.exp (-((d / B) * t ^ 2) / 2) := by
    funext t
    change Real.sqrt (1 + d * w / B) * Real.exp (-(d * t ^ 2) / (2 * B)) = _
    congr 2
    ring
  have hwA : 1 + d / B * w = 1 + d * w / B := by ring
  have hwpos : 0 < Real.sqrt (1 + d / B * w) := Real.sqrt_pos_of_pos (by positivity)
  have hBu : B + d * u = (1 + a) ^ 2 := by
    dsimp [B, pairDenominator, u]
    ring
  have hBw : B + d * w = (1 + a) ^ 2 * (1 + d * (v : ℝ)) := by
    dsimp [B, pairDenominator, w, contrastVariance]
    ring
  rw [hF]
  change (∫ t, _ ∂gaussianReal 0 w.toNNReal) = 1 ∧
    ∀ x : ℝ, (∫ t, _ ∂gaussianReal ((1 + a) * x) u.toNNReal) = _
  simp_rw [integral_const_mul, quadratic_integral _ _ _ hq]
  constructor
  · rw [hrw, ← hwA]
    simp [hwpos.ne']
  · intro x
    rw [hru, ← hwA]
    have hscale : 1 + d / B * u = (1 + a) ^ 2 / B := by
      calc
        1 + d / B * u = (B + d * u) / B := by field_simp [hBne]
        _ = _ := by rw [hBu]
    have hwscale : 1 + d / B * w = (1 + d / B * u) * (1 + d * (v : ℝ)) := by
      rw [hscale]
      calc
        1 + d / B * w = (B + d * w) / B := by field_simp [hBne]
        _ = _ := by rw [hBw]; ring
    have hupos : 0 < 1 + d / B * u := by positivity
    have he : -(d / B * ((1 + a) * x) ^ 2) / (2 * (1 + d / B * u)) =
        -(d * x ^ 2) / 2 := by
      rw [hscale]
      have ha' : 1 + a ≠ 0 := by positivity
      field_simp [hBne, ha', hd.ne']
    rw [he]
    conv_lhs => enter [1]; rw [hwscale, Real.sqrt_mul hupos.le]
    have hs := (Real.sqrt_pos_of_pos hupos).ne'
    calc
      _ = (Real.sqrt (1 + d / B * u) * (Real.sqrt (1 + d / B * u))⁻¹) *
          (Real.sqrt (1 + d * (v : ℝ)) * Real.exp (-(d * x ^ 2) / 2)) := by ring
      _ = _ := by simp [hs]

/-- The pointwise factorization of the quadratic form in orthogonal contrasts. -/
theorem triple_contrast_split (x y z : ℝ) :
    let m := (x + y + z) / 3
    (x - m) ^ 2 + (y - m) ^ 2 + (z - m) ^ 2 =
      (x - y) ^ 2 / 2 + 2 * ((x + y) / 2 - z) ^ 2 / 3 := by
  dsimp
  ring

/-- The common coordinate keeps its variance under the weight. The other
two coordinates contribute the tilted transverse variance to each marginal. -/
theorem triple_tilted_variance (a d : ℝ) (v : ℝ≥0)
    (ha : 0 ≤ a) (hd : 0 < d)
    (hsmall : 0 < 2 * (1 + a) ^ 2 * (1 + d * (v : ℝ)) - 3 * d * (1 + a) * (v : ℝ)) :
    0 < tripleStrength a d v ∧
    (1 - 2 * a) * (v : ℝ) / 3 +
        2 * (1 + a) * (v : ℝ) / (3 * (1 + tripleStrength a d v * (1 + a) * (v : ℝ))) =
      (v : ℝ) / (1 + d * (v : ℝ)) := by
  have hD : 0 < tripleStrength a d v := div_pos (by positivity) hsmall
  refine ⟨hD, ?_⟩
  have h₁ : 0 < 1 + tripleStrength a d v * (1 + a) * (v : ℝ) := by positivity
  have h₂ : 0 < 1 + d * (v : ℝ) := by positivity
  have h₃ : 1 + a ≠ 0 := by positivity
  let C : ℝ := 2 * (1 + a) ^ 2 * (1 + d * (v : ℝ))
  let B : ℝ := C - 3 * d * (1 + a) * (v : ℝ)
  have hB : 0 < B := hsmall
  have hC : 0 < C := by dsimp [C]; positivity
  have hratio : 1 + tripleStrength a d v * (1 + a) * (v : ℝ) = C / B := by
    change 1 + (3 * d / B) * (1 + a) * (v : ℝ) = C / B
    field_simp [hB.ne']
    dsimp [B]
    ring
  rw [hratio]
  have hdiv : 2 * (1 + a) * (v : ℝ) / (3 * (C / B)) =
      2 * (1 + a) * (v : ℝ) * B / (3 * C) := by
    field_simp [hB.ne', hC.ne']
  rw [hdiv]
  dsimp [B, C]
  field_simp [h₂.ne', h₃]
  ring

end
end Window.Pairs
