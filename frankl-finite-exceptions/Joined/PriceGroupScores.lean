module

public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-! The simultaneous score failure probability of a sample of fixed size. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
noncomputable section

namespace Diffuse

set_option maxHeartbeats 850000 in
theorem price_group_score_failure {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : Fin q → Ω → ℝ)
    (A η : ℝ) (hη : 0 < η) (ha : ∀ j, Measurable (a j))
    (haA : ∀ j x, |a j x| ≤ A)
    (hMean : ∀ j, (7/5)*η ≤ ∫ x, a j x ∂μ)
    (m : ℕ) (hm : 0 < m) :
    let Q := Measure.pi (fun _ : Fin m => μ)
    Q.real {X | ∃ j, (∑ i, a j (X i)) ≤ (m:ℝ)*η} ≤
      (q:ℝ)*(A^2/((m:ℝ)*((2/5)*η)^2)) := by
  intro Q
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hη' : 0 < (2/5:ℝ)*η := by positivity
  let L (j : Fin q) := {X : Fin m → Ω | (∑ i, a j (X i)) ≤ (m:ℝ)*η}
  have hL (j : Fin q) : Q.real (L j) ≤ A^2/((m:ℝ)*((2/5)*η)^2) := by
    let f (X : Fin m → Ω) := ∑ i, a j (X i)
    have hLp : MemLp (a j) 2 μ :=
      (memLp_top_of_bound (ha j).aestronglyMeasurable A (ae_of_all _ fun x => haA j x)).mono_exponent le_top
    have hLp' (i : Fin m) : MemLp (fun X : Fin m → Ω => a j (X i)) 2 Q :=
      hLp.comp_measurePreserving (measurePreserving_eval _ i)
    have hf : MemLp f 2 Q := memLp_finsetSum _ (fun i _ => hLp' i)
    have hFi : (∫ X, f X ∂Q) = (m:ℝ)*(∫ x, a j x ∂μ) := by
      unfold f
      rw [integral_finsetSum _ (fun i _ => (hLp' i).integrable (by norm_num))]
      have h (i : Fin m) : (∫ X : Fin m → Ω, a j (X i) ∂Q) = ∫ x, a j x ∂μ := by
        rw [← (measurePreserving_eval (fun _ : Fin m => μ) i).map_eq,
          integral_map (measurable_pi_apply i).aemeasurable (ha j).aestronglyMeasurable]
      simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hV : variance f Q ≤ (m:ℝ)*A^2 := by
      have hEq : variance f Q = ∑ i : Fin m, variance (a j) μ := by
        have h := variance_sum_pi (μ := fun _ : Fin m => μ) (X := fun _ => a j) (fun _ => hLp)
        have he : f = ∑ i : Fin m, fun X : Fin m → Ω => a j (X i) := by
          funext X
          simp only [f,Finset.sum_apply]
        rw [he]
        exact h
      rw [hEq]
      apply (sum_le_sum (fun i _ => show variance (a j) μ ≤ A^2 from ?_)).trans_eq
      · simp [nsmul_eq_mul]
      have hA₀ : 0 ≤ A := (abs_nonneg _).trans (haA j (Classical.choice (nonempty_of_isProbabilityMeasure μ)))
      rw [variance_eq_sub hLp]
      have h := integral_mono_ae (hLp.integrable_sq) (integrable_const (A^2)) (ae_of_all _ fun x => by
        change a j x ^ 2 ≤ A^2
        rw [← sq_abs (a j x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (haA j x) 2)
      simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
      exact (sub_le_self _ (sq_nonneg _)).trans h
    let c := (m:ℝ)*((2/5)*η)
    have hc : 0 < c := mul_pos hmR hη'
    have hSub : L j ⊆ {ω | c ≤ |f ω - ∫ x, f x ∂Q|} := by
      intro X hX
      have h := mul_le_mul_of_nonneg_left (hMean j) hmR.le
      change f X ≤ (m:ℝ)*η at hX
      change c ≤ |f X - ∫ x, f x ∂Q|
      rw [hFi,abs_of_nonpos (by linarith only [h,hX,mul_nonneg hmR.le hη'.le])]
      dsimp [c]
      linarith only [h,hX]
    refine (measureReal_mono hSub).trans ?_
    have h := meas_ge_le_variance_div_sq hf hc
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    change Q.real _ ≤ (ENNReal.ofReal (variance f Q / c^2)).toReal at hb
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hb
    refine hb.trans ((div_le_div_of_nonneg_right hV (sq_nonneg _)).trans_eq ?_)
    unfold c
    field_simp
  have hEq : {X : Fin m → Ω | ∃ j, (∑ i, a j (X i)) ≤ (m:ℝ)*η} = ⋃ j, L j := by
    ext X
    simp [L]
  rw [hEq]
  exact (measureReal_iUnion_fintype_le (μ := Q) L).trans
    ((sum_le_sum fun j _ => hL j).trans_eq (by simp [nsmul_eq_mul]))

end Diffuse
