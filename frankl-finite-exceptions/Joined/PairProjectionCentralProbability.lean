module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Joined.PairFirstStopProbability
public import Joined.PairProjectionFields

@[expose] public section

open Finset Window Filter
open scoped Topology

namespace WindowRanks

open Classical in
/-- A small mean-square field variation along the actual stopped
chain, together with §24.3, gives the normalized central-field
comparison in probability. -/
theorem pair_projection_central_probability (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁) (S : ℕ → ℝ) (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hGain : Tendsto (fun i => D.gain i+(D.M i : ℝ)^2/D.K i) atTop (𝓝 0))
    (hVar : LittleO (fun i => (D.tests i).average (fun o u =>
      (pairProjectionFieldValue (D.tests i) ((chainOfOrders o).row ((D.tests i).cutoff o u))-
        pairProjectionFieldValue (D.tests i) ((chainOfOrders o).row 0))^2)) (fun i => (S i)^2)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (D.tests i).average (fun o u =>
      if δ*S i < |pairProjectionFieldValue (D.tests i) ((chainOfOrders o).row 0)-
        ((D.tests i).cutoff o u : ℝ)| then 1 else 0)) atTop (𝓝 0) := by
  classical
  intro δ hδ
  let O i := ChainOrders (Split.pure (D.s.params i) (D.K i))
  let f i := D.tests i
  let x (i : ℕ) (o : O i) (u : Fin (f i).count) := (f i).cutoff o u
  let G (i : ℕ) (o : O i) (j : ℤ) := pairProjectionFieldValue (f i) ((chainOfOrders o).row j)
  let D₁ (i : ℕ) (o : O i) (u : Fin (f i).count) := |(x i o u : ℝ)-G i o (x i o u)|
  let D₂ (i : ℕ) (o : O i) (u : Fin (f i).count) := |G i o (x i o u)-G i o 0|
  let P₁ i := (f i).average (fun o u => if δ/2 ≤ D₁ i o u then (1 : ℝ) else 0)
  let P₂ i := (f i).average (fun o u => if δ/2*S i < D₂ i o u then (1 : ℝ) else 0)
  have hP₁ : Tendsto P₁ atTop (𝓝 0) :=
    pair_first_stop_probability_limit D c₁ hc hD hGain _ (by positivity)
  have hP₂ : Tendsto P₂ atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro y hy
      filter_upwards [hD.2.2.2.2] with i hf
      exact hy.trans_le (div_nonneg (sum_nonneg fun o _ => sum_nonneg fun u _ =>
        mul_nonneg (hf.1 u) (show 0 ≤ (if δ/2*S i < D₂ i o u then (1 : ℝ) else 0)
          from by split_ifs <;> norm_num)) (by positivity))
    · intro y hy
      let η := y*(δ/2)^2/2
      have hη : 0 < η := by positivity
      filter_upwards [hS,hD.2.2.2.2,hVar η hη] with i hi hf hSmall
      have hA : 0 < δ/2*S i := mul_pos (by positivity) (zero_lt_one.trans_le hi)
      let e := (δ/2*S i)^2
      have he : 0 < e := sq_pos_of_pos hA
      have hp (o : O i) (u : Fin (f i).count) :
          e*(if δ/2*S i < D₂ i o u then (1 : ℝ) else 0) ≤
            (G i o (x i o u)-G i o 0)^2 := by
        split_ifs with h
        · rw [mul_one,← sq_abs (G i o (x i o u)-G i o 0)]
          exact pow_le_pow_left₀ hA.le h.le 2
        · simpa only [mul_zero] using sq_nonneg (G i o (x i o u)-G i o 0)
      have H : e*P₂ i ≤ (f i).average (fun o u => (G i o (x i o u)-G i o 0)^2) := by
        unfold P₂ PrivateRankTests.average Window.expectation
        rw [← mul_div_assoc]
        simp only [mul_sum,mul_left_comm (a := e)]
        exact div_le_div_of_nonneg_right (sum_le_sum fun o _ => sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (hp o u) (hf.1 u)) (by positivity)
      have hSmall' : (f i).average (fun o u => (G i o (x i o u)-G i o 0)^2) ≤ η*(S i)^2 :=
        (le_abs_self _).trans (by
          rw [abs_of_nonneg (sq_nonneg (S i))] at hSmall
          exact hSmall)
      have hE : η*(S i)^2 = (y/2)*e := by unfold η e; ring
      have hY := (H.trans hSmall').trans_eq hE
      have hBound : P₂ i ≤ y/2 := le_of_mul_le_mul_left (by simpa only [mul_comm (a := y/2)] using hY) he
      exact hBound.trans_lt (by linarith)
  have hUpper : ∀ᶠ i in atTop,
      (f i).average (fun o u =>
        if δ*S i < |G i o 0-(x i o u : ℝ)| then 1 else 0) ≤ P₁ i+P₂ i := by
    filter_upwards [hD.2.2.2.2,hS] with i hf hi
    have hB (o : O i) (u : Fin (f i).count) :
        (if δ*S i < |G i o 0-(x i o u : ℝ)| then (1 : ℝ) else 0) ≤
          (if δ/2 ≤ D₁ i o u then 1 else 0)+(if δ/2*S i < D₂ i o u then 1 else 0) := by
      have hTri : |G i o 0-(x i o u : ℝ)| ≤ D₁ i o u+D₂ i o u := by
        unfold D₁ D₂
        simpa only [abs_sub_comm] using abs_sub_le (x i o u : ℝ) (G i o (x i o u)) (G i o 0)
      have hS' : δ/2 ≤ δ/2*S i := le_mul_of_one_le_right (by positivity) hi
      by_cases hF : δ*S i < |G i o 0-(x i o u : ℝ)|
      · by_cases h₁ : δ/2 ≤ D₁ i o u
        · simp only [if_pos hF,if_pos h₁]
          exact le_add_of_nonneg_right (by split_ifs <;> norm_num)
        · have h₂ : δ/2*S i < D₂ i o u := by linarith only [hF,h₁,hTri,hS']
          simp only [if_pos hF,if_neg h₁,if_pos h₂,zero_add,le_refl]
      · simp only [if_neg hF]
        exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    unfold P₁ P₂ PrivateRankTests.average Window.expectation
    rw [← add_div,← sum_add_distrib]
    simp only [← sum_add_distrib,← mul_add]
    exact div_le_div_of_nonneg_right (sum_le_sum fun o _ => sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (hB o u) (hf.1 u)) (by positivity)
  refine squeeze_zero' ?_ hUpper (by simpa only [add_zero] using hP₁.add hP₂)
  filter_upwards [hD.2.2.2.2] with i hf
  unfold PrivateRankTests.average Window.expectation
  exact div_nonneg (sum_nonneg fun o _ => sum_nonneg fun u _ =>
    mul_nonneg (hf.1 u) (by dsimp only; split_ifs <;> norm_num)) (by positivity)

end WindowRanks
