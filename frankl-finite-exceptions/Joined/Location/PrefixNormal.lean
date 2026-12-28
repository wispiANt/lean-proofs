module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic
public import Joined.Window.Basic

@[expose] public section

namespace Window.Location

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

theorem normal_cdf_mono : Monotone normalCDF := by
  intro x y hxy
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.mpr hxy))

private theorem normal_pdf_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hRoot : 1 ≤ Real.sqrt (2 * Real.pi) :=
    (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith [Real.pi_gt_three])
  have hInv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hRoot
  have hExp : Real.exp (-(x^2) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num))
  calc
    _ ≤ 1 * Real.exp (-(x^2) / 2) := mul_le_mul_of_nonneg_right hInv (Real.exp_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using hExp

theorem normal_cdf_increment {x y : ℝ} (hxy : x ≤ y) :
    normalCDF y - normalCDF x ≤ y - x := by
  let μ := gaussianReal 0 1
  have hSet : Set.Iic y \ Set.Iic x = Set.Ioc x y := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le]
    exact and_comm
  have hm := measureReal_sdiff (μ := μ) (Set.Iic_subset_Iic.mpr hxy) measurableSet_Iic
  rw [hSet] at hm
  change μ.real (Set.Ioc x y) = normalCDF y - normalCDF x at hm
  rw [← hm]
  unfold Measure.real
  change (gaussianReal 0 1 (Set.Ioc x y)).toReal ≤ _
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
  · calc
      _ ≤ ∫ _ in Set.Ioc x y, (1 : ℝ) := by
        apply setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
          (integrableOn_const (by simp)) measurableSet_Ioc
        exact fun z _ => normal_pdf_le_one z
      _ = _ := by simp [hxy]
  · exact integral_nonneg fun z => gaussianPDFReal_nonneg _ _ z

theorem normal_cdf_neg_one_pos : 0 < normalCDF (-1) := by
  unfold normalCDF
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
  · have hInt := (integrable_gaussianPDFReal 0 1).integrableOn
      (s := Set.Iic (-1 : ℝ))
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun z => gaussianPDFReal_nonneg _ _ z) hInt).2
    have hFull : Function.support (gaussianPDFReal 0 1) = Set.univ :=
      Set.eq_univ_of_forall fun z => (gaussianPDFReal_pos _ _ z one_ne_zero).ne'
    rw [hFull, Set.univ_inter]
    have hSub : Set.Ioc (-2 : ℝ) (-1) ⊆ Set.Iic (-1) := fun _ hz => hz.2
    exact (by simp [Real.volume_Ioc] : 0 < volume (Set.Ioc (-2 : ℝ) (-1))).trans_le (measure_mono hSub)
  · exact integral_nonneg fun z => gaussianPDFReal_nonneg _ _ z

noncomputable def prefixCoeff (n m : ℕ) (x : Fin n) : ℝ :=
  (if x.val < m then 1 else 0) - (m : ℝ) / n

theorem prefix_coeff_centered {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    Centered (prefixCoeff n m) := by
  classical
  unfold Centered prefixCoeff
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_univ, Fintype.card_fin, mul_one]
  change ((initialSegment n m).card : ℝ) - (n : ℝ) * ((m : ℝ) / n) = 0
  rw [card_initialSegment hm, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
  ring

theorem score_prefix_coeff {n m d : ℕ} {X : Row n} (hX : X ∈ slice n d) :
    score (prefixCoeff n m) X = (prefixCount m X : ℝ) - (d : ℝ) * (m / (n : ℝ)) := by
  classical
  unfold score prefixCoeff
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, mem_slice.mp hX]
  have hFilter : X.filter (fun y => y.val < m) = X ∩ initialSegment n m := by
    ext y
    simp [initialSegment]
  rw [hFilter]
  rfl

theorem prefix_coeff_second_moment {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    (∑ i, (prefixCoeff n m i)^2) = (m : ℝ) * (1 - (m : ℝ) / n) := by
  classical
  let p := (m : ℝ) / n
  have hSum : (∑ i : Fin n, if i.val < m then (1 : ℝ) else 0) = m := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_initialSegment hm
  calc
    _ = ∑ i : Fin n, ((if i.val < m then (1 : ℝ) else 0) * (1 - (p + p)) + p^2) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i.val < m <;> simp [prefixCoeff, p, hi] <;> ring
    _ = _ := by
      simp only [sum_add_distrib, ← sum_mul, hSum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [p]
      field_simp
      <;> ring

noncomputable def prefixNormalizer (n d m : ℕ) : ℝ :=
  Real.sqrt ((d : ℝ) * (m * (1 - (m : ℝ) / n)) / ((n : ℝ) - 1))

/-- Apply the existing uniform slice normal approximation to a normalized
prefix score. This gives the prefix-count CDF at every real threshold. -/
theorem prefix_count_normal (hCLT : Stmt_2_13a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n d m : ℕ, 0 < d → 2 * d ≤ n → 0 < m → m < n →
      ∀ y : ℝ,
      |density (slice n d) (fun X => (prefixCount m X : ℝ) ≤ y) -
        normalCDF ((y - (d : ℝ) * (m / (n : ℝ))) /
          (prefixNormalizer n d m * Real.sqrt (1 - (d : ℝ) / n)))| ≤
        C / prefixNormalizer n d m := by
  classical
  obtain ⟨C, hC, hN⟩ := hCLT
  refine ⟨C, hC, ?_⟩
  intro n d m hd hdn hm hmn y
  let σ := prefixNormalizer n d m
  let S := slice n d
  let v (i : Fin n) := prefixCoeff n m i / σ
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnn : 0 < (n : ℝ) - 1 := by
    have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    linarith
  have hM : (m : ℝ) / n < 1 := (div_lt_one hn').2 (by exact_mod_cast hmn)
  have hσ₂ : 0 < (d : ℝ) * (m * (1 - (m : ℝ) / n)) / ((n : ℝ) - 1) :=
    div_pos (mul_pos (by exact_mod_cast hd) (mul_pos (by exact_mod_cast hm) (sub_pos.mpr hM))) hnn
  have hσ : 0 < σ := Real.sqrt_pos.2 hσ₂
  have hcenter : Centered v := by
    unfold Centered v
    rw [← sum_div, prefix_coeff_centered hn hmn.le, zero_div]
  have hNorm : ((d : ℝ) * ∑ i, (v i)^2) / ((n : ℝ) - 1) = 1 := by
    simp only [v, div_pow, ← sum_div, prefix_coeff_second_moment hn hmn.le]
    rw [show σ^2 = (d : ℝ) * (m * (1 - (m : ℝ) / n)) / ((n : ℝ) - 1)
      from Real.sq_sqrt hσ₂.le]
    have hM' : (1 : ℝ) - (m : ℝ) / n ≠ 0 := (sub_pos.mpr hM).ne'
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hnm : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn.ne')
    field_simp [hM', hd', hm', hnm]
  have hBound : maxAbs v ≤ 1 / σ := by
    unfold maxAbs
    rw [← Real.coe_toNNReal (1 / σ) (by positivity), NNReal.coe_le_coe]
    refine Finset.sup_le_iff.mpr fun i _ => Real.toNNReal_mono ?_
    rw [show v i = prefixCoeff n m i / σ from rfl, abs_div, abs_of_pos hσ]
    apply div_le_div_of_nonneg_right _ hσ.le
    have hM₀ : 0 ≤ (m : ℝ) / n := by positivity
    unfold prefixCoeff
    by_cases h : i.val < m
    · rw [ite_eq_left h, abs_of_nonneg (sub_nonneg.mpr hM.le)]
      linarith
    · rw [ite_eq_right h, zero_sub, abs_neg, abs_of_nonneg hM₀]
      exact hM.le
  have hCDF := hN n d hdn v hcenter hNorm
  have hSets : S.filter (fun X => (prefixCount m X : ℝ) ≤ y) =
      S.filter (fun X => score v X ≤ (y - (d : ℝ) * (m / (n : ℝ))) / σ) := by
    ext X
    simp only [mem_filter, and_congr_right_iff]
    intro hX
    have hScore : score v X = ((prefixCount m X : ℝ) - (d : ℝ) * (m / (n : ℝ))) / σ := by
      unfold score v
      rw [← sum_div]
      rw [← score_prefix_coeff (m := m) hX]
      rfl
    rw [hScore, div_le_div_iff_of_pos_right hσ, sub_le_sub_iff_right]
  unfold density at *
  rw [hSets]
  rw [← div_div]
  exact (hCDF _).trans (by simpa only [mul_one_div, σ] using mul_le_mul_of_nonneg_left hBound hC.le)

end Window.Location
