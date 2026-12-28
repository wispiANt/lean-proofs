module

public import Joined.PriceNoiseDecay

@[expose] public section

/-! Dimension-uniform correlation bounds for the random section in §4.1. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Diffuse.PriceNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Correlation of a function without constant and linear part. -/
private lemma pair_two_interior {φ : E → ℝ} (hm : Measurable φ) (hφ : MemLp φ 2 (stdGaussian E))
    (hz : ∫ y, φ y ∂(stdGaussian E) = 0)
    (hl : ∀ v : E, ∫ y, φ y * ⟪v, y⟫ ∂(stdGaussian E) = 0) {c : ℝ} (hc0 : c ≠ 0) (hc : c ^ 2 < 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → E}
    (h : IsPair μ X Y c) :
    |∫ ω, φ (X ω) * φ (Y ω) ∂μ| ≤ c ^ 2 * ∫ y, φ y ^ 2 ∂(stdGaussian E) := by
  set N := ∫ y, φ y ^ 2 ∂(stdGaussian E) with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ ↦ sq_nonneg _
  have hp : 0 < c ^ 2 := by positivity
  rw [h.integral_eq (isPair_basic hc.le) (F := fun p ↦ φ p.1 * φ p.2) (by fun_prop)]
  simp only
  rw [integral_mul_T hc.le hφ hφ]
  have hc2 : (c ^ 2) ^ 2 ≤ 1 := by nlinarith
  obtain ⟨m1, e1⟩ := T_sq hc.le hm hφ
  obtain ⟨m2, -⟩ := T_sq hc2 hm hφ
  have h1 := cs hφ m1
  have h2 := cs hφ m2
  have h3 := T_contract_two hm hφ hz hl hp hc
  rw [← e1] at h2
  rw [← hN] at h1 h2 h3
  set A := ∫ x, T c φ x ^ 2 ∂(stdGaussian E)
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have h4 : A ≤ N * c ^ 4 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc A ^ 2 ≤ N * _ := h2
      _ ≤ N * (N * (c ^ 2) ^ 4) := mul_le_mul_of_nonneg_left h3 hN0
      _ = (N * c ^ 4) ^ 2 := by ring
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ N * A := h1
    _ ≤ N * (N * c ^ 4) := mul_le_mul_of_nonneg_left h4 hN0
    _ = _ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → E} {φ : E → ℝ} {c : ℝ}

private theorem pair_plain (hφ : MemLp φ 2 (stdGaussian E)) (h : IsPair μ X Y c) :
    |∫ ω, φ (X ω) * φ (Y ω) ∂μ| ≤ ∫ y, φ y ^ 2 ∂(stdGaussian E) := by
  have hcs := cs (hφ.comp_measurePreserving h.fst) (hφ.comp_measurePreserving h.snd)
  have hx : (∫ w, φ (X w)^2 ∂μ) = ∫ z, φ z^2 ∂(stdGaussian E) := by
    rw [← h.fst.map_eq,integral_map h.mX.aemeasurable (h.fst.map_eq ▸ hφ.integrable_sq.aestronglyMeasurable)]
  have hy : (∫ w, φ (Y w)^2 ∂μ) = ∫ z, φ z^2 ∂(stdGaussian E) := by
    rw [← h.snd.map_eq,integral_map h.mY.aemeasurable (h.snd.map_eq ▸ hφ.integrable_sq.aestronglyMeasurable)]
  simp only [Function.comp_apply,hx,hy] at hcs
  exact abs_le_of_sq_le_sq (by simpa only [pow_two] using hcs) (integral_nonneg fun _ => sq_nonneg _)

private theorem pair_zero (hm : Measurable φ) (h : IsPair μ X Y 0) :
    (∫ ω, φ (X ω) * φ (Y ω) ∂μ) = (∫ x, φ x ∂(stdGaussian E)) ^ 2 := by
  rw [h.integral_eq (isPair_basic (by norm_num : (0:ℝ)^2 ≤ 1))
    (F := fun p => φ p.1 * φ p.2) (by fun_prop)]
  norm_num only [zero_smul, zero_add, zero_pow, sub_zero, Real.sqrt_one, one_smul]
  rw [integral_prod_mul, pow_two]

theorem pair_two (hm : Measurable φ) (hφ : MemLp φ 2 (stdGaussian E))
    (hz : ∫ y, φ y ∂(stdGaussian E) = 0)
    (hl : ∀ v : E, ∫ y, φ y * ⟪v, y⟫ ∂(stdGaussian E) = 0)
    (hc : c ^ 2 ≤ 1) (h : IsPair μ X Y c) :
    |∫ ω, φ (X ω) * φ (Y ω) ∂μ| ≤ c ^ 2 * ∫ y, φ y ^ 2 ∂(stdGaussian E) := by
  by_cases h0 : c = 0
  · subst c
    rw [pair_zero hm h,hz]
    norm_num
  rcases hc.eq_or_lt with hc|hc
  · simpa only [hc,one_mul] using pair_plain hφ h
  · exact pair_two_interior hm hφ hz hl h0 hc h

/-- Centering alone gives the bound by the absolute correlation. -/
theorem pair_one (hm : Measurable φ) (hφ : MemLp φ 2 (stdGaussian E))
    (hz : ∫ y, φ y ∂(stdGaussian E) = 0)
    (hc : c ^ 2 ≤ 1) (h : IsPair μ X Y c) :
    |∫ ω, φ (X ω) * φ (Y ω) ∂μ| ≤ |c| * ∫ y, φ y ^ 2 ∂(stdGaussian E) := by
  by_cases h0 : c = 0
  · subst c
    rw [pair_zero hm h,hz]
    norm_num
  rcases hc.eq_or_lt with hc|hc
  · have hc' : |c| = 1 := by nlinarith [sq_abs c,abs_nonneg c]
    simpa only [hc',one_mul] using pair_plain hφ h
  set N := ∫ x, φ x ^ 2 ∂(stdGaussian E) with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  have hp : 0 < c^2 := by positivity
  have hc2 : (c^2)^2 ≤ 1 := by nlinarith
  rw [h.integral_eq (isPair_basic hc.le) (F := fun p => φ p.1 * φ p.2) (by fun_prop)]
  simp only
  rw [integral_mul_T hc.le hφ hφ]
  obtain ⟨m1,e1⟩ := T_sq hc.le hm hφ
  obtain ⟨m2,-⟩ := T_sq hc2 hm hφ
  have h₁ := cs hφ m1
  have h₂ := cs hφ m2
  have h₃ := T_contract_one hm hφ hz hp hc
  rw [← e1] at h₂
  rw [← hN] at h₁ h₂ h₃
  set A := ∫ x, T c φ x ^ 2 ∂(stdGaussian E)
  have hA : A ≤ N*c^2 := by
    apply (abs_le_of_sq_le_sq' _ (by positivity)).2
    calc
      A^2 ≤ N * _ := h₂
      _ ≤ N * (N*(c^2)^2) := mul_le_mul_of_nonneg_left h₃ hN0
      _ = (N*c^2)^2 := by ring
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ N*A := h₁
    _ ≤ N*(N*c^2) := mul_le_mul_of_nonneg_left hA hN0
    _ = (|c| * N)^2 := by rw [mul_pow,sq_abs]; ring

end Diffuse.PriceNoise
