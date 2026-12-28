module

public import Joined.SectionScoreNormalize

@[expose] public section

/-! The total centered score has unit limiting slice variance. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology RealInnerProductSpace
noncomputable section

namespace Diffuse

theorem section_mean_square_le {ι : Type*} [Fintype ι] (ζ : ι → ℝ) (N P : ℝ)
    (hN : 0 < N) (hP : 0 < P) :
    N*((∑ j, ζ j)/(N*P))^2 ≤ ((Fintype.card ι:ℝ)/N)*((∑ j, ζ j^2)/P^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset ι) ζ (fun _ => 1)
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hEq : N*((∑ j, ζ j)/(N*P))^2 = (∑ j, ζ j)^2/(N*P^2) := by
    field_simp
  rw [hEq,div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [mul_one,mul_comm] using h

set_option maxHeartbeats 850000 in
theorem section_joined_variance_limit {ι : ℕ → Type*} [∀ i, Fintype (ι i)] {M : ℕ → ℕ}
    (ζ : ∀ i, ι i → ℝ) (v w : ∀ i, Vec (M i)) (r p P σ : ℕ → ℝ)
    (hPos : ∀ᶠ i in atTop, 0 < p i ∧ p i < 1 ∧ 0 < P i ∧ 0 < r i ∧
      0 < (Fintype.card (ι i):ℝ)+M i ∧ 0 < σ i ∧ σ i^2 = p i*(1-p i))
    (hSum : ∀ᶠ i in atTop, (∑ j, (ζ i j)^2)/(P i^2*r i)+‖v i‖^2 = 1 ∧ (∑ j, w i j) = 0)
    (hRatio : Tendsto (fun i => (Fintype.card (ι i):ℝ)/((Fintype.card (ι i):ℝ)+M i)) atTop (𝓝 0))
    (hp : Tendsto p atTop (𝓝 0))
    (hpr : Tendsto (fun i => p i*r i) atTop (𝓝 1))
    (hNorm : Tendsto (fun i => ‖w i-v i‖) atTop (𝓝 0)) :
    let N (i : ℕ) := (Fintype.card (ι i):ℝ)+M i
    let m (i : ℕ) := (∑ j, ζ i j)/(N i*P i)
    let c (i : ℕ) (j : ι i ⊕ Fin (M i)) := sectionJoinedScore (ζ i) (w i).ofLp (P i) (σ i) j-m i
    (∀ᶠ i in atTop, (∑ j, c i j) = 0) ∧
    Tendsto (fun i => p i*(∑ j, (c i j)^2)) atTop (𝓝 1) := by
  intro N m c
  let a (i : ℕ) := (∑ j, (ζ i j)^2)/(P i^2*r i)
  let G (i : ℕ) := ‖w i‖^2-‖v i‖^2
  have ha : ∀ᶠ i in atTop, 0 ≤ a i ∧ a i ≤ 1 ∧ ‖v i‖ ≤ 1 := by
    filter_upwards [hPos,hSum] with i hi hs
    have h₀ : 0 ≤ a i := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (sq_nonneg _) hi.2.2.2.1.le)
    change a i+‖v i‖^2 = 1 ∧ _ at hs
    exact ⟨h₀,by nlinarith only [hs.1,sq_nonneg ‖v i‖],le_of_sq_le_sq (by nlinarith only [hs.1,h₀]) zero_le_one⟩
  have hG : Tendsto G atTop (𝓝 0) := by
    have hB := hNorm.const_mul 3
    rw [mul_zero] at hB
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_const_nhds.squeeze' hB (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [ha,hNorm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with i hai hni
    have h₁ := norm_add_le (w i-v i) (v i)
    rw [sub_add_cancel] at h₁
    have h₂ : ‖w i‖+‖v i‖ ≤ 3 := by linarith only [h₁,hni,hai.2.2]
    have h₃ := abs_norm_sub_norm_le (w i) (v i)
    rw [show G i = ‖w i‖^2-‖v i‖^2 from rfl,Real.norm_eq_abs,show ‖w i‖^2-‖v i‖^2 = (‖w i‖-‖v i‖)*(‖w i‖+‖v i‖) by ring,
      abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul h₃ h₂ (by positivity) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hA : Tendsto (fun i => (p i*r i-1)*a i) atTop (𝓝 0) := by
    have hlim := (hpr.sub_const 1).abs
    simp only [sub_self,abs_zero] at hlim
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [ha] with i hi
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hi.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hi.2.1
  have hV' : Tendsto (fun i => (1/(1-p i)-1)*‖v i‖^2) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).div ((tendsto_const_nhds (x := (1:ℝ))).sub hp) (by norm_num : (1:ℝ)-0 ≠ 0)
    change Tendsto (fun i => 1/(1-p i)) atTop (𝓝 (1/(1-0))) at h
    have h' : Tendsto (fun i => 1/(1-p i)) atTop (𝓝 (1:ℝ)) := by
      simpa only [sub_zero,div_one] using h
    have hlim := (h'.sub_const 1).abs
    norm_num at hlim
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [ha] with i hi
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖v i‖)]
    simpa only [one_div] using
      (mul_le_of_le_one_right (abs_nonneg (1/(1-p i)-1)) (pow_le_one₀ (norm_nonneg _) hi.2.2 : ‖v i‖^2 ≤ 1))
  have hG' : Tendsto (fun i => G i/(1-p i)) atTop (𝓝 0) := by
    have h := hG.div ((tendsto_const_nhds (x := (1:ℝ))).sub hp) (by norm_num : (1:ℝ)-0 ≠ 0)
    change Tendsto (fun i => G i / (1-p i)) atTop (𝓝 (0/(1-0))) at h
    simpa only [sub_zero,zero_div] using h
  have hCenter : Tendsto (fun i => p i*N i*(m i)^2) atTop (𝓝 0) := by
    have h := hRatio.mul hpr
    rw [zero_mul] at h
    refine tendsto_const_nhds.squeeze' h ?_ ?_
    · filter_upwards [hPos] with i hi
      exact mul_nonneg (mul_nonneg hi.1.le hi.2.2.2.2.1.le) (sq_nonneg _)
    · filter_upwards [hPos,ha] with i hi hai
      obtain ⟨hp₀,_,hP₀,hr₀,hN₀,_,_⟩ := hi
      have hB := section_mean_square_le (ζ i) (N i) (P i) hN₀ hP₀
      have h₀ : p i*N i*(m i)^2 ≤ (Fintype.card (ι i):ℝ)/N i*(p i*r i)*a i := by
        rw [mul_assoc]
        have hE : (Fintype.card (ι i):ℝ)/N i*(p i*r i)*a i =
            p i*(((Fintype.card (ι i):ℝ)/N i)*((∑ j, ζ i j^2)/P i^2)) := by
          unfold a
          field_simp
        rw [hE]
        exact mul_le_mul_of_nonneg_left hB hp₀.le
      exact h₀.trans (mul_le_of_le_one_right (by positivity) hai.2.1)
  have hTotal := (((hA.add hV').add hG').sub hCenter).const_add 1
  simp only [add_zero,sub_zero] at hTotal
  have hTotal' : (fun i => 1+((p i*r i-1)*a i+(1/(1-p i)-1)*‖v i‖^2+G i/(1-p i)-
      p i*N i*(m i)^2)) =ᶠ[atTop] fun i => p i*(∑ j, (c i j)^2) := by
    filter_upwards [hPos,hSum] with i hi hs
    obtain ⟨hp₀,hp₁,hP₀,hr₀,hN₀,hσ₀,hσ₁⟩ := hi
    obtain ⟨hZ,hS⟩ := section_joined_score_sq (ζ i) (w i).ofLp (P i) (σ i) hs.2
    simp only [Fintype.card_fin] at hS
    change (∑ j, (c i j)^2) = _ at hS
    rw [hS,← EuclideanSpace.real_norm_sq_eq]
    have he : p i*((∑ j, ζ i j^2)/P i^2+‖w i‖^2/σ i^2-N i*(m i)^2) =
        (p i*r i)*a i+‖w i‖^2/(1-p i)-p i*N i*(m i)^2 := by
      rw [hσ₁]
      unfold a
      field_simp
    rw [he]
    change a i+‖v i‖^2 = 1 ∧ _ at hs
    conv_lhs => arg 1; rw [← hs.1]
    unfold G
    ring
  refine ⟨hSum.mono (fun i hs => ?_),hTotal.congr' hTotal'⟩
  have h := (section_joined_score_sq (ζ i) (w i).ofLp (P i) (σ i) hs.2).1
  simpa only [Fintype.card_fin] using h

end Diffuse
