module

public import Joined.G4Half.NearHalf
public import Joined.PriceNoiseDensity

@[expose] public section

/-! The near-half estimate for independent vectors on a product space. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Standard rows with sum zero made from independent standard vectors. -/
noncomputable def rows {r : ℕ} (z : Fin r → E) (i : Fin r) : E :=
  √((r : ℝ) / (r - 1)) • (z i - (1 / (r : ℝ)) • ∑ k, z k)

/-- The score of `A` seen from `x` with noise of variance `t`. -/
noncomputable def score (A : Set E) (t : ℝ) (x : E) : ℝ :=
  probit ((stdGaussian E).real {z | x + √t • z ∈ A})

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma rows_eq {r : ℕ} (z : Rows (Fin r) E) (i : Fin r) :
    rows (WithLp.ofLp z) i = rot (√((r : ℝ) / (r - 1))) z i := by
  unfold rows rot cen
  simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, Fintype.card_fin, mul_ite, mul_one,
    mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_sub,
    smul_smul, ← Finset.smul_sum]

lemma V_eq_score {A : Set E} (hA : MeasurableSet A) (t : ℝ) (x : E) :
    V (ind A) t x = score A t x := by rw [V, heat_ind hA]; rfl

theorem near_half_pi {r : ℕ} (hr : 2 ≤ r) {A : Set E} (hA : MeasurableSet A)
    (h : ∀ x : Fin r → E, (∀ i, x i ∈ A) → ∑ i, x i ≠ 0) (hA0 : 2 / 5 ≤ (stdGaussian E).real A)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 - 1 / ((r : ℝ) - 1)) :
    (∀ z : Fin r → E, ∑ i, score A (1 - s) (√s • rows z i) ≤ 0) ∧
    Integrable (fun z : Fin r → E ↦ (∑ i, score A (1 - s) (√s • rows z i)) ^ 2)
      (Measure.pi fun _ ↦ stdGaussian E) ∧
    ∫ z : Fin r → E, (∑ i, score A (1 - s) (√s • rows z i)) ^ 2
        ∂(Measure.pi fun _ ↦ stdGaussian E) ≤
      nearC r * (1 / 2 - (stdGaussian E).real A) ^ expo r := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hα : √((r : ℝ) / (r - 1)) ^ 2 * (1 - 1 / (Fintype.card (Fin r) : ℝ)) = 1 := by
    have : (0 : ℝ) < r - 1 := by linarith
    rw [Fintype.card_fin, sq_sqrt (by positivity)]; field_simp
  obtain ⟨h1, h2, h3⟩ := near_half_rows (ι := Fin r) (by simpa using hr) hA h hA0 hα hs0
    (by simpa using hs1)
  simp only [← rows_eq, V_eq_score hA, Fintype.card_fin] at h1 h2 h3
  have hm : Measurable (WithLp.toLp 2 : (Fin r → E) → Rows (Fin r) E) := by fun_prop
  rw [← map_rows] at h2 h3
  refine ⟨fun z ↦ h1 (WithLp.toLp 2 z), ?_, ?_⟩
  · exact (integrable_map_measure h2.aestronglyMeasurable hm.aemeasurable).1 h2
  · rw [integral_map hm.aemeasurable h2.aestronglyMeasurable] at h3
    exact h3

end HalfBound
