module

public import Joined.SplitProjectionBounds
public import Joined.Tree.CurvatureErrorLimits
public import Joined.Tree.CurvatureNormalBudget
public import Joined.Tree.CurvatureStatement

@[expose] public section

open Finset Filter Window WindowRanks
open scoped BigOperators Topology

namespace WindowTree

/-- The paper's reservoir controls both finite projection errors on
the same eventual window. -/
theorem curvature_window_projection (D : PairCutoffSequence) (c₁ : ℝ) (hc : 0 < c₁)
    (hD : D.Valid c₁) (hP : D.Projected) (B : ℕ → ℝ)
    (hB : ∀ᶠ i in atTop, 1+|D.mean i|+D.gain i ≤ B i)
    (hsmall : LittleO (fun i => (D.M i : ℝ)^2/D.K i) B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      1 ≤ B i ∧ |D.mean i| ≤ B i ∧ D.gain i ≤ B i ∧
      pairAggregateError (D.tests i) ≤ C*(D.M i : ℝ)*B i ∧
      (D.tests i).average (fun o u => (D.residual i o u)^2) ≤ C*(D.M i : ℝ)*B i := by
  obtain ⟨C,hC,H⟩ := split_projection c₁ hc
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hB,hsmall 1 one_pos,H D hD hP,hD.2.2.2.2] with i hB hsmall hR hf
  have hG : 0 ≤ D.gain i := private_merger_gain_nonneg (D.tests i) hf
  have hB₁ : 1 ≤ B i := by linarith only [hB,hG,abs_nonneg (D.mean i)]
  have hB₂ : |D.mean i| ≤ B i := by linarith only [hB,hG]
  have hB₃ : D.gain i ≤ B i := by linarith only [hB,abs_nonneg (D.mean i)]
  have hm : 0 ≤ (D.M i : ℝ)^2/D.K i := by positivity
  rw [abs_of_nonneg hm,abs_of_nonneg (by linarith only [hB₁] : 0 ≤ B i),one_mul] at hsmall
  have hS := mul_le_mul_of_nonneg_left (add_le_add hB₃ hsmall)
    (mul_nonneg hC.le (Nat.cast_nonneg (D.M i)))
  have hU : pairAggregateError (D.tests i) + (D.tests i).average (fun o u => (D.residual i o u)^2) ≤
      2*C*(D.M i : ℝ)*B i := hR.trans (hS.trans_eq (by ring))
  have hA : 0 ≤ pairAggregateError (D.tests i) := by
    unfold pairAggregateError Window.expectation
    refine div_nonneg (sum_nonneg fun o _ => add_nonneg ?_ ?_) (by positivity)
    · exact sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg
        (mul_nonneg (hf.1 u) (hf.1 v)) (sq_nonneg _)
    · positivity
  have hB₀ : 0 ≤ (D.tests i).average (fun o u => (D.residual i o u)^2) := by
    unfold PrivateRankTests.average Window.expectation
    exact div_nonneg (sum_nonneg fun o _ => sum_nonneg fun u _ => mul_nonneg (hf.1 u) (sq_nonneg _)) (by positivity)
  exact ⟨hB₁,hB₂,hB₃,by linarith only [hU,hB₀],by linarith only [hU,hA]⟩

/-- Convert a paper little-oh comparison to the usual normalized
real limit under the eventual positivity of the comparison scale. -/
theorem curvature_little_o_ratio (f g : ℕ → ℝ) (h : LittleO f g)
    (hg : ∀ᶠ i in atTop, 0 < g i) : Tendsto (fun i => f i/g i) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),hg] with i hi hgi
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hgi]
  exact ((div_le_iff₀ hgi).mpr (by simpa only [abs_of_pos hgi] using hi)).trans_lt (by linarith)

/-- The product mean-square error has the little-oh scale required
for pairing with the cutoff residual. -/
theorem curvature_window_normal_error (M P D Q A κ : ℕ → ℝ) (C c : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c)
    (hscale : Tendsto (fun i => M i/P i) atTop (𝓝 0))
    (hQ : Tendsto (fun i => Q i/D i) atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, 0 ≤ M i ∧ 1 ≤ P i ∧ 1 ≤ D i ∧ 0 ≤ Q i ∧
      0 ≤ A i ∧ A i ≤ 2/P i ∧ D i ≤ C*M i ∧ c*(P i)^2 ≤ κ i) :
    Tendsto (fun i => Real.sqrt (curvatureNormalError (κ i) (M i/P i) (Q i/P i) (A i))*
      Real.sqrt (M i*D i)/D i) atTop (𝓝 0) := by
  have h' : ∀ᶠ i in atTop, 0 ≤ M i ∧ 1 ≤ P i ∧ 1 ≤ D i ∧ 0 ≤ Q i ∧
      0 ≤ A i ∧ A i ≤ 2/P i ∧ D i ≤ C*M i := by
    filter_upwards [h] with i ⟨hM,hP,hD,hQ,hA,hA',hMD,_⟩
    exact ⟨hM,hP,hD,hQ,hA,hA',hMD⟩
  have hLimit := (curvature_conditional_error_limit M P D Q A C hC hscale hQ h').const_mul
    (max 1 (1/c))
  simp only [mul_zero] at hLimit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
  · filter_upwards [h] with i ⟨hM,hP,hD,_,_,_,_,_⟩
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by linarith only [hD])
  · filter_upwards [h] with i ⟨hM,hP,hD,hQ,hA,hA',hMD,hκ⟩
    have hP' : 0 < P i := by linarith only [hP]
    have hκ' : 0 < κ i := (mul_pos hc (sq_pos_of_pos hP')).trans_le hκ
    have h₁ : 0 ≤ Q i/P i := div_nonneg hQ hP'.le
    have h₂ : 0 ≤ A i*M i/P i := div_nonneg (mul_nonneg hA hM) hP'.le
    have h₃ : 0 ≤ 1/(P i)^2 := by positivity
    have hL : 0 ≤ Real.sqrt (M i*Q i/(P i)^2)+Q i/P i+A i*M i/P i :=
      add_nonneg (add_nonneg (Real.sqrt_nonneg _) h₁) h₂
    have hT : Real.sqrt (curvatureNormalError (κ i) (M i/P i) (Q i/P i) (A i)) ≤
        Real.sqrt (M i*Q i/(P i)^2)+Q i/P i+A i*M i/P i+1/κ i := by
      apply (Real.sqrt_le_left (add_nonneg hL (by positivity))).mpr
      unfold curvatureNormalError
      rw [div_mul_div_comm,← sq,show A i^2*(M i/P i)^2 = (A i*M i/P i)^2 by ring]
      have hh := Real.sq_sqrt (show 0 ≤ M i*Q i/(P i)^2 by positivity)
      have hInv : 0 ≤ 1/κ i := by positivity
      nlinarith only [hh,mul_nonneg (Real.sqrt_nonneg (M i*Q i/(P i)^2)) h₁,
        mul_nonneg (Real.sqrt_nonneg (M i*Q i/(P i)^2)) h₂,
        mul_nonneg (Real.sqrt_nonneg (M i*Q i/(P i)^2)) hInv,
        mul_nonneg h₁ h₂,mul_nonneg h₁ hInv,mul_nonneg h₂ hInv]
    have hI : 1/κ i ≤ (1/c)*(1/(P i)^2) :=
      (div_le_div_of_nonneg_left zero_le_one (mul_pos hc (sq_pos_of_pos hP')) hκ).trans_eq (by ring)
    have hfac : 0 ≤ Real.sqrt (M i*D i)/D i := by positivity
    have hC₀ : 0 ≤ max 1 (1/c) := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
    have hT' := hT.trans (add_le_add le_rfl hI)
    have hT'' : Real.sqrt (curvatureNormalError (κ i) (M i/P i) (Q i/P i) (A i)) ≤
        max 1 (1/c)*(Real.sqrt (M i*Q i/(P i)^2)+Q i/P i+A i*M i/P i+1/(P i)^2) := by
      refine hT'.trans ?_
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left hL (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) h₃)
    calc
      _ ≤ (max 1 (1/c)*(Real.sqrt (M i*Q i/(P i)^2)+Q i/P i+A i*M i/P i+1/(P i)^2))*(Real.sqrt (M i*D i)/D i) :=
        by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hT'' hfac
      _ = _ := by ring

end WindowTree
