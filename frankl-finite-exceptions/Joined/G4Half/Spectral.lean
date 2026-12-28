module

public import Joined.G4Half.Split
public import Joined.PriceNoiseDecay

@[expose] public section

/-! The spectral step without Hermite polynomials: the second moment of `∑ u (rows i)` controls the
distance of `u` to its linear part. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {r : ℕ}

/-- Correlation of a function without constant and linear part. -/
lemma pair_two {φ : E → ℝ} (hm : Measurable φ) (hφ : MemLp φ 2 (stdGaussian E))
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

/-- The linear part. -/
lemma exists_linear (u : E → ℝ) (hu : MemLp u 2 (stdGaussian E)) :
    ∃ b : E, ∀ v : E, ∫ x, u x * ⟪v, x⟫ ∂(stdGaussian E) = ⟪b, v⟫ := by
  set e := stdOrthonormalBasis ℝ E
  refine ⟨∑ i, (∫ x, u x * ⟪e i, x⟫ ∂(stdGaussian E)) • e i, fun v ↦ ?_⟩
  have h1 : ∀ x : E, u x * ⟪v, x⟫ = ∑ i, ⟪e i, v⟫ * (u x * ⟪e i, x⟫) := by
    intro x
    rw [← e.sum_inner_mul_inner v x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm v]; ring
  simp only [h1]
  have h2 : ∀ i, Integrable (fun x ↦ ⟪e i, v⟫ * (u x * ⟪e i, x⟫)) (stdGaussian E) :=
    fun i ↦ (hu.integrable_mul (memLp_inner (e i))).const_mul _
  rw [integral_finsetSum _ fun i _ ↦ h2 i, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, real_inner_smul_left]; ring

/-- **Spectral step.** -/
theorem spectral (hr : 3 ≤ r) {u : E → ℝ} (hm : Measurable u) (hu : MemLp u 2 (stdGaussian E)) :
    ∃ b : E, (∀ v : E, ∫ x, u x * ⟪v, x⟫ ∂(stdGaussian E) = ⟪b, v⟫) ∧
      Integrable (fun x ↦ (u x - ⟪b, x⟫) ^ 2) (stdGaussian E) ∧
      ∫ x, (u x - ⟪b, x⟫) ^ 2 ∂(stdGaussian E) ≤
        ∫ z, (∑ i, u (rows z i)) ^ 2 ∂(Measure.pi fun _ : Fin r ↦ stdGaussian E) := by
  have hr2 : 2 ≤ r := by omega
  obtain ⟨b, hb⟩ := exists_linear u hu
  refine ⟨b, hb, (hu.sub (memLp_inner b)).integrable_sq, ?_⟩
  set c := ∫ x, u x ∂(stdGaussian E) with hc
  set φ : E → ℝ := fun x ↦ u x - ⟪b, x⟫ - c with hφd
  have hφm : Measurable φ := by fun_prop
  have hφ : MemLp φ 2 (stdGaussian E) := (hu.sub (memLp_inner b)).sub (memLp_const c)
  have hui := hu.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hbi := (memLp_inner b).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hz : ∫ y, φ y ∂(stdGaussian E) = 0 := by
    have i1 : Integrable (fun x ↦ u x - ⟪b, x⟫) (stdGaussian E) := hui.sub hbi
    rw [hφd, integral_sub i1 (integrable_const c), integral_sub hui hbi, Diffuse.PriceNoise.integral_inner]
    simp [hc]
  have hl : ∀ v : E, ∫ y, φ y * ⟪v, y⟫ ∂(stdGaussian E) = 0 := by
    intro v
    have hv := memLp_inner v
    have hvi := hv.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have i1 : Integrable (fun x ↦ u x * ⟪v, x⟫) (stdGaussian E) := hu.integrable_mul hv
    have i2 : Integrable (fun x ↦ ⟪b, x⟫ * ⟪v, x⟫) (stdGaussian E) :=
      (memLp_inner b).integrable_mul hv
    have e : ∀ y, φ y * ⟪v, y⟫ = u y * ⟪v, y⟫ - ⟪b, y⟫ * ⟪v, y⟫ - c * ⟪v, y⟫ := fun y ↦ by
      rw [hφd]; ring
    have i3 : Integrable (fun x ↦ u x * ⟪v, x⟫ - ⟪b, x⟫ * ⟪v, x⟫) (stdGaussian E) := i1.sub i2
    simp only [e]
    rw [integral_sub i3 (hvi.const_mul c), integral_sub i1 i2, integral_const_mul, Diffuse.PriceNoise.integral_inner,
      hb]
    have h2 : ∫ x, ⟪b, x⟫ * ⟪v, x⟫ ∂(stdGaussian E) = ⟪b, v⟫ := by
      have p1 := integral_inner_sq (E := E) (b + v)
      have e2 : ∀ x : E, ⟪b + v, x⟫ ^ 2 = ⟪b, x⟫ ^ 2 + 2 * (⟪b, x⟫ * ⟪v, x⟫) + ⟪v, x⟫ ^ 2 :=
        fun x ↦ by rw [inner_add_left]; ring
      have j1 := (memLp_inner b).integrable_sq
      have j2 := hv.integrable_sq
      have j3 : Integrable (fun x ↦ ⟪b, x⟫ ^ 2 + 2 * (⟪b, x⟫ * ⟪v, x⟫)) (stdGaussian E) :=
        j1.add (i2.const_mul 2)
      simp only [e2] at p1
      rw [integral_add j3 j2, integral_add j1 (i2.const_mul 2), integral_const_mul,
        integral_inner_sq, integral_inner_sq, norm_add_sq_real] at p1
      linarith
    rw [h2]; ring
  set N := ∫ y, φ y ^ 2 ∂(stdGaussian E) with hN
  have hN0 : 0 ≤ N := integral_nonneg fun _ ↦ sq_nonneg _
  have hφi := hφ.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hφ2 := hφ.integrable_sq
  have hleft : ∫ x, (u x - ⟪b, x⟫) ^ 2 ∂(stdGaussian E) = c ^ 2 + N := by
    have e : ∀ x, (u x - ⟪b, x⟫) ^ 2 = (c ^ 2 + (2 * c) * φ x) + φ x ^ 2 := fun x ↦ by
      rw [hφd]; ring
    have i1 : Integrable (fun x ↦ c ^ 2 + (2 * c) * φ x) (stdGaussian E) :=
      (integrable_const _).add (hφi.const_mul _)
    simp only [e]
    rw [integral_add i1 hφ2, integral_add (integrable_const _) (hφi.const_mul _),
      integral_const_mul, hz]
    simp [hN]
  rw [hleft]
  -- the rows
  set μ := Measure.pi fun _ : Fin r ↦ stdGaussian E
  have hfam := isFam_rows (E := E) hr2
  have hpair : ∀ i j : Fin r, i ≠ j →
      IsPair μ (fun z : Fin r → E ↦ rows z i) (fun z ↦ rows z j) (-rho r) := by
    intro i j hij
    have := hfam.pair hij (by simp [eq]) (by simp [eq]) (by simp [eq, hij, hij.symm])
    simpa [eq, hij, rho] using this
  have hpres : ∀ i : Fin r, MeasurePreserving (fun z : Fin r → E ↦ rows z i) μ (stdGaussian E) := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin r, i ≠ j := by
      by_cases h : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h]; simp⟩
      · exact ⟨⟨0, by omega⟩, h⟩
    exact (hpair i j hj).fst
  have hL : ∀ i : Fin r, MemLp (fun z : Fin r → E ↦ φ (rows z i)) 2 μ := fun i ↦
    hφ.comp_measurePreserving (hpres i)
  have hLi : ∀ i, Integrable (fun z : Fin r → E ↦ φ (rows z i)) μ := fun i ↦
    (hL i).integrable (by norm_num)
  have hsum : ∀ z : Fin r → E, ∑ i, u (rows z i) = r * c + ∑ i, φ (rows z i) := by
    intro z
    have h0 : ∑ i, rows z i = 0 := by
      have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
      have := sum_rot (√((r : ℝ) / (r - 1))) (WithLp.toLp 2 z : Rows (Fin r) E)
      simpa only [← rows_eq] using this
    have h1 : ∑ i, ⟪b, rows z i⟫ = 0 := by rw [← inner_sum, h0, inner_zero_right]
    simp only [hφd, Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have e : ∀ z : Fin r → E, (∑ i, u (rows z i)) ^ 2 = ((r * c) ^ 2 +
      (2 * (r * c)) * ∑ i, φ (rows z i)) + ∑ i, ∑ j, φ (rows z i) * φ (rows z j) := by
    intro z; rw [hsum, ← Finset.sum_mul_sum]; ring
  have k1 : Integrable (fun z : Fin r → E ↦ ∑ i, φ (rows z i)) μ :=
    integrable_finsetSum _ fun i _ ↦ hLi i
  have k2 : ∀ i j, Integrable (fun z : Fin r → E ↦ φ (rows z i) * φ (rows z j)) μ := fun i j ↦
    (hL i).integrable_mul (hL j)
  have k3 : Integrable (fun z : Fin r → E ↦ ∑ i, ∑ j, φ (rows z i) * φ (rows z j)) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ k2 i j
  have k4 : Integrable (fun z : Fin r → E ↦ (r * c) ^ 2 + (2 * (r * c)) * ∑ i, φ (rows z i)) μ :=
    (integrable_const _).add (k1.const_mul _)
  simp only [e]
  rw [integral_add k4 k3, integral_add (integrable_const _) (k1.const_mul _), integral_const_mul,
    integral_finsetSum _ fun i _ ↦ hLi i, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ k2 i j]
  have v1 : ∀ i, ∫ z : Fin r → E, φ (rows z i) ∂μ = 0 := fun i ↦ by
    rw [← hz, ← (hpres i).map_eq, integral_map (hpres i).aemeasurable hφm.aestronglyMeasurable]
  have v2 : ∀ i j, (if i = j then (1 + rho r ^ 2) * N else 0) - rho r ^ 2 * N ≤
      ∫ z : Fin r → E, φ (rows z i) * φ (rows z j) ∂μ := by
    intro i j
    split_ifs with hij
    · subst hij
      refine le_of_eq ?_
      have : ∫ z : Fin r → E, φ (rows z i) * φ (rows z i) ∂μ = N := by
        rw [hN, ← (hpres i).map_eq, integral_map (hpres i).aemeasurable
          (hφm.pow_const 2).aestronglyMeasurable]
        exact integral_congr_ae (Eventually.of_forall fun z ↦ (sq _).symm)
      rw [this]; ring
    · have h0 := rho_pos hr2
      have h1 := rho_le hr
      have := (abs_le.1 (pair_two hφm hφ hz hl (c := -rho r) (by linarith : -rho r < 0).ne
        (by nlinarith) (hpair i j hij))).1
      rw [neg_sq] at this
      linarith
  simp only [v1, Finset.sum_const_zero, mul_zero, integral_const, probReal_univ, one_smul,
    add_zero]
  have h3 : r * ((1 + rho r ^ 2) * N) - r * (r * (rho r ^ 2 * N)) ≤
      ∑ i, ∑ j, ∫ z : Fin r → E, φ (rows z i) * φ (rows z j) ∂μ := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ v2 i j)
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hρ : rho r * (r - 1) = 1 := by unfold rho; exact one_div_mul_cancel (by linarith)
  have h4 : N ≤ r * ((1 + rho r ^ 2) * N) - r * (r * (rho r ^ 2 * N)) := by
    have e1 : r * ((1 + rho r ^ 2) * N) - r * (r * (rho r ^ 2 * N)) =
        r * (1 - rho r * (rho r * (r - 1))) * N := by ring
    rw [e1, hρ, mul_one]
    have h1 := rho_le hr
    have : 1 ≤ r * (1 - rho r) := by nlinarith
    nlinarith
  have h5 : c ^ 2 ≤ (r * c) ^ 2 := by
    rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg c) (by nlinarith)
  simp only [integral_finsetSum _ fun j _ ↦ k2 _ j]
  linarith

end HalfBound
