module

public import Joined.Location.ClipNormalize
public import Joined.Location.HalfspaceTransfer
public import Joined.Location.HomogeneousRegression

@[expose] public section

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

/-- The actual regression halfspace has vanishing disagreement with a
test which has a diffuse halfspace approximation. -/
theorem regression_halfspace_limit {r d : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hd : Tendsto d atTop atTop)
    (v : (i : ℕ) → Fin (r i*d i) → ℝ) (g : (i : ℕ) → Test (r i*d i))
    (hData : ∀ᶠ i in atTop, (∑ x, v i x) = 0 ∧
      ∀ X ∈ slice (r i*d i) (d i), g i X ∈ Set.Icc 0 1)
    (hNorm : Tendsto (fun i => (∑ x, (v i x)^2)/(r i:ℝ)) atTop (𝓝 1))
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hFit : Tendsto (fun i => expectation (slice (r i*d i) (d i))
      (fun X => |g i X-halfspaceScore (v i) X|)) atTop (𝓝 0)) :
    let L i := r i*d i
    let b i := _root_.Location.regressionCoeff (univ : Row (L i)) (d i) (g i)
    Tendsto (fun i => (∑ x, (b i x)^2)/(r i:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun i => expectation (slice (L i) (d i))
      (fun X => |g i X-halfspaceScore (b i) X|)) atTop (𝓝 0) := by
  intro L b
  let M (i : ℕ) := (univ : Row (L i))
  let V i := vfac (M i) (d i)
  let E i := V i*(∑ x, (v i x)^2)
  let c (i : ℕ) (x : Fin (L i)) := (1/√(E i))*v i x
  let G i := V i*(∑ x, (b i x-v i x)^2)
  obtain ⟨hE,hDiff⟩ := homogeneous_regression_limit hr hd v g hData hNorm hMax hFit
  have hE' : Tendsto E atTop (𝓝 1) := hE
  have hDiff' : Tendsto (fun i => V i*(∑ x, (b i x-c i x)^2)) atTop (𝓝 0) := hDiff
  have hCoef : Tendsto (fun i => 1/√(E i)) atTop (𝓝 1) := by
    simpa only [Pi.div_def,Function.comp_def,Real.sqrt_one,div_one] using
      (tendsto_const_nhds (x := (1:ℝ))).div (Real.continuous_sqrt.continuousAt.tendsto.comp hE')
        (by norm_num : √(1:ℝ) ≠ 0)
  have hSize : ∀ᶠ i in atTop, 0 < d i ∧ 2*d i ≤ L i ∧ d i < (M i).card := by
    filter_upwards [hr.eventually_ge_atTop 2,hd.eventually_gt_atTop 0] with i hRi hDi
    have h2 : 2*d i ≤ L i := Nat.mul_le_mul_right (d i) hRi
    exact ⟨hDi,h2,by simp only [M,card_univ,Fintype.card_fin]; omega⟩
  have hG : Tendsto G atTop (𝓝 0) := by
    have hC := ((hCoef.sub (tendsto_const_nhds (x := (1:ℝ)))).pow 2).mul hE'
    have hTop : Tendsto (fun i => 2*(V i*(∑ x, (b i x-c i x)^2)+
        (1/√(E i)-1)^2*E i)) atTop (𝓝 0) := by
      simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,add_zero,mul_zero] using
        (hDiff'.add hC).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop ?_ ?_
    · filter_upwards [hSize] with i hi
      exact mul_nonneg (vfac_pos hi.1 hi.2.2).le (sum_nonneg fun _ _ => sq_nonneg _)
    · filter_upwards [hSize] with i hi
      have hV := (vfac_pos hi.1 hi.2.2).le
      have hcv : V i*(∑ x, (c i x-v i x)^2) = (1/√(E i)-1)^2*E i := by
        have he (x : Fin (L i)) : (c i x-v i x)^2 = (1/√(E i)-1)^2*(v i x)^2 := by
          unfold c
          ring
        simp only [he,← mul_sum,E]
        ring
      have hNum : ∑ x, (b i x-v i x)^2 ≤ 2*((∑ x, (b i x-c i x)^2)+(∑ x, (c i x-v i x)^2)) := by
        rw [mul_add,mul_sum,mul_sum,← sum_add_distrib]
        exact sum_le_sum fun x _ => by
          nlinarith only [sq_nonneg (b i x-c i x-(c i x-v i x))]
      exact (mul_le_mul_of_nonneg_left hNum hV).trans_eq (by rw [← hcv]; ring)
  have hEnergy : Tendsto (fun i => (d i:ℝ)/L i*(∑ x, (v i x)^2)) atTop (𝓝 1) := by
    apply hNorm.congr'
    filter_upwards [hSize,hr.eventually_gt_atTop 0] with i hi hRi
    have hR : (r i:ℝ) ≠ 0 := by exact_mod_cast hRi.ne'
    have hD : (d i:ℝ) ≠ 0 := by exact_mod_cast hi.1.ne'
    unfold L
    push_cast
    field_simp
  constructor
  · let Z i := V i*(∑ x, (b i x)^2)
    have hZ : Tendsto (fun i => √(Z i)) atTop (𝓝 1) := by
      apply Metric.tendsto_nhds.2
      intro ρ hρ
      have h₁ := (Real.continuous_sqrt.continuousAt.tendsto.comp hE').eventually
        (Metric.ball_mem_nhds (√(1:ℝ)) (show 0 < ρ/2 by positivity))
      have h₂ := hG.eventually (gt_mem_nhds (show 0 < (ρ/2)^2 by positivity))
      filter_upwards [h₁,h₂,hSize] with i hi hG' hS
      have h₃ := _root_.Location.weighted_norm_gap (M i) (b i) (v i) (V i) (vfac_pos hS.1 hS.2.2).le
      have h₄ : dist (√(Z i)) (√(E i)) < ρ/2 := by
        rw [Real.dist_eq,← sq_lt_sq₀ (abs_nonneg _) (by positivity),sq_abs]
        exact h₃.trans_lt hG'
      have h₅ : dist (√(E i)) 1 < ρ/2 := by simpa only [Function.comp_def,Real.sqrt_one] using hi
      exact (dist_triangle _ _ _).trans_lt (by linarith only [h₄,h₅])
    have hVZ : Tendsto Z atTop (𝓝 1) := by
      have hPow : Tendsto (fun i => (√(Z i))^2) atTop (𝓝 1) := by
        simpa only [one_pow] using hZ.pow 2
      apply hPow.congr'
      filter_upwards [hSize] with i hi
      exact Real.sq_sqrt (mul_nonneg (vfac_pos hi.1 hi.2.2).le (sum_nonneg fun _ _ => sq_nonneg _))
    have hDen : Tendsto (fun i => (r i:ℝ)*V i) atTop (𝓝 1) := homogeneous_variance_factor_limit hr hd
    have hQuot := hVZ.div hDen (by norm_num : (1:ℝ) ≠ 0)
    rw [div_one] at hQuot
    apply hQuot.congr'
    filter_upwards [hSize,hr.eventually_gt_atTop 0] with i hi hRi
    have hV := (vfac_pos hi.1 hi.2.2).ne'
    have hR : (r i:ℝ) ≠ 0 := by exact_mod_cast hRi.ne'
    simp only [Z,Pi.div_def]
    field_simp [show V i ≠ 0 from hV]
  · have hMom : Tendsto (fun i => expectation (slice (L i) (d i))
        (fun X => (score (v i) X-score (b i) X)^2)) atTop (𝓝 0) := by
      apply hG.congr'
      filter_upwards [hSize,hData] with i hi hD
      have hB := _root_.Location.regression_coeff_centered (M i) (d i) hi.1 hi.2.2 (g i)
      change (∑ x, b i x) = 0 at hB
      let w (x : Fin (L i)) := b i x-v i x
      have hw : ∑ x, w x = 0 := by unfold w; rw [sum_sub_distrib,hB,hD.1,sub_self]
      have he (X : Row (L i)) : (score (v i) X-score (b i) X)^2 = (∑ x ∈ X,w x)^2 := by
        unfold score w
        rw [sum_sub_distrib]
        ring
      have hh := smean_sq' hi.2.2.le hw
      change (smean (M i) (d i) (fun X => (∑ x ∈ X,w x)^2)) = G i at hh
      simp only [he]
      simpa only [smean_eq,expectation,slice,card_powersetCard,M] using hh.symm
    have hVal : ∀ᶠ i in atTop, 2*d i ≤ L i ∧ Centered (v i) := by
      filter_upwards [hSize,hData] with i hi hD
      exact ⟨hi.2.1,hD.1⟩
    have hSigns := halfspace_l1_transfer_tendsto (fun i => slice (L i) (d i))
      (fun i => score (v i)) (fun i => score (b i))
      ⟨8,by norm_num,diffuse_small_ball v hVal hEnergy hMax⟩ hMom
    have hTop : Tendsto (fun i => expectation (slice (L i) (d i))
        (fun X => |g i X-halfspaceScore (v i) X|)+expectation (slice (L i) (d i))
        (fun X => |halfspaceScore (v i) X-halfspaceScore (b i) X|)) atTop (𝓝 0) := by
      simpa only [add_zero,halfspaceScore,L] using hFit.add hSigns
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop
      (.of_forall fun _ => by unfold expectation; exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
      (.of_forall fun i => ?_)
    unfold expectation
    rw [← add_div,← sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum fun X _ => abs_sub_le _ (halfspaceScore (v i) X) _) (by positivity)

end Window.Location
