module

public import Joined.EventualRoundingProbability
public import Joined.PairCutoffLaws
public import Joined.PairProjectionFields

@[expose] public section

open Finset Window Filter
open scoped Topology BigOperators

namespace WindowRanks

set_option maxHeartbeats 600000

open Classical in
/-- The central pair field has the desired L² projection once its
normalized stopped discrepancy is small in probability and it has
a cubic moment bound. The cutoff's approximation is the original
hypothesis of §24.5. -/
theorem pair_central_rounding_projection (D : PairCutoffSequence) (S : ℕ → ℝ)
    (hS : ∀ᶠ i in atTop, 1 ≤ S i) (hV : ∀ᶠ i in atTop, (D.tests i).Valid)
    (C : ℝ) (hC : 0 ≤ C)
    (hClose : ∀ δ : ℝ, 0 < δ → Tendsto (fun i => (D.tests i).average (fun o u =>
      if δ*S i < |pairProjectionFieldValue (D.tests i) ((chainOfOrders o).row 0)-
        ((D.tests i).cutoff o u : ℝ)| then 1 else 0)) atTop (𝓝 0))
    (hCub : ∀ᶠ i in atTop,
      (D.tests i).average (fun o _ => (|pairProjectionFieldValue (D.tests i) ((chainOfOrders o).row 0)|/S i)^3)+
        (D.tests i).average (fun o u => (|((D.tests i).cutoff o u : ℝ)|/S i)^3) ≤ C)
    (hApprox : LittleO (fun i => (D.tests i).average (fun o u => D.residual i o u ^ 2))
      (fun i => (S i)^2)) :
    LittleO (fun i => (D.tests i).average (fun o _ =>
      (pairProjectionFieldValue (D.tests i) ((chainOfOrders o).row 0) - D.mean i -
        score (D.coeff i) ((chainOfOrders o).row 0))^2)) (fun i => (S i)^2) := by
  classical
  let O i := ChainOrders (Split.pure (D.s.params i) (D.K i))
  let Ω i := O i × Fin (D.tests i).count
  let w (i : ℕ) (x : Ω i) := (D.tests i).weight x.2/(Fintype.card (O i) : ℝ)
  let field (i : ℕ) (x : Ω i) := pairProjectionFieldValue (D.tests i) ((chainOfOrders x.1).row 0)
  let stop (i : ℕ) (x : Ω i) : ℝ := (D.tests i).cutoff x.1 x.2
  let score₀ (i : ℕ) (x : Ω i) := D.mean i+score (D.coeff i) ((chainOfOrders x.1).row 0)
  let F i x := field i x/S i
  let T i x := stop i x/S i
  let Z i x := score₀ i x/S i
  have hAvg (i : ℕ) (g : Ω i → ℝ) :
      (∑ x, w i x*g x) = (D.tests i).average (fun o u => g (o,u)) := by
    unfold w PrivateRankTests.average Window.expectation
    simp only [Ω,Fintype.sum_prod_type,div_mul_eq_mul_div,← sum_div,card_univ,O]
  have hw : ∀ᶠ i in atTop, ∀ (x : Ω i), 0 ≤ w i x :=
    hV.mono fun _ hf x => div_nonneg (hf.1 x.2) (by positivity)
  have hMass : ∀ᶠ i in atTop, ∑ x, w i x = 1 := by
    filter_upwards [hV] with i hf
    simpa only [mul_one] using (hAvg i (fun _ => 1)).trans (by
      unfold PrivateRankTests.average
      rw [← show (𝔼 o : O i, ∑ u, (D.tests i).weight u*1) =
        expectation univ (fun o : O i => ∑ u, (D.tests i).weight u*1) from expect_eq_sum_div_card _ _]
      simp only [mul_one,hf.2.1,expect_const univ_nonempty])
  have hGood (δ : ℝ) (hδ : 0 < δ) : Tendsto
      (fun i => ∑ x, if δ < |F i x-T i x| then w i x else 0) atTop (𝓝 0) := by
    apply (hClose δ hδ).congr'
    filter_upwards [hS] with i hi
    have hSi : 0 < S i := zero_lt_one.trans_le hi
    rw [← hAvg i (fun x => if δ*S i < |field i x-stop i x| then 1 else 0)]
    apply sum_congr rfl
    intro x _
    have he : δ < |F i x-T i x| ↔ δ*S i < |field i x-stop i x| := by
      unfold F T
      rw [← sub_div,abs_div,abs_of_pos hSi,lt_div_iff₀ hSi]
    by_cases ht : δ < |F i x-T i x|
    · simp only [if_pos ht,if_pos (he.mp ht),mul_one]
    · simp only [if_neg ht,if_neg (mt he.mpr ht),mul_zero]
  have hMom : ∀ᶠ i in atTop, (∑ x, w i x*|F i x|^(3 : ℝ)) +
      (∑ x, w i x*|T i x|^(3 : ℝ)) ≤ C := by
    filter_upwards [hS,hCub] with i hi hc
    rw [hAvg,hAvg]
    simpa only [F,T,abs_div,abs_of_nonneg (zero_le_one.trans hi),Real.rpow_ofNat,field,stop] using hc
  have hr (i : ℕ) : (∑ x, w i x*(T i x-Z i x)^2) =
      (D.tests i).average (fun o u => D.residual i o u ^ 2)/(S i)^2 := by
    rw [hAvg]
    unfold T Z
    simp only [← sub_div,div_pow,PrivateRankTests.average,Window.expectation,← mul_div_assoc,
      ← sum_div,div_div,mul_comm (a := (S i)^2)]
    congr 1
    exact sum_congr rfl (fun o _ => sum_congr rfl (fun u _ => by unfold stop score₀ PairCutoffSequence.residual; ring))
  have hApprox' : Tendsto (fun i => ∑ x, w i x*(T i x-Z i x)^2) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro d hd
      filter_upwards [hw] with i hw'
      exact hd.trans_le (sum_nonneg fun x _ => mul_nonneg (hw' x) (sq_nonneg _))
    · intro d hd
      filter_upwards [hApprox (d/2) (by positivity),hS] with i hi hsi
      rw [hr]
      have H : (D.tests i).average (fun o u => D.residual i o u ^ 2) ≤ d/2*(S i)^2 := by
        change |(D.tests i).average (fun o u => D.residual i o u ^ 2)| ≤ d/2*|(S i)^2| at hi
        rw [abs_of_nonneg (sq_nonneg (S i))] at hi
        exact (le_abs_self _).trans hi
      exact ((div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hsi))).mpr H).trans_lt (by linarith)
  have hLim := eventual_rounding_field_projection_limit w F T Z 3 C (by norm_num) hC hw hMass
    hGood hMom hApprox'
  intro ε hε
  filter_upwards [(tendsto_order.mp hLim).2 ε hε,hS,hw] with i hlim hi hwi
  rw [hAvg] at hlim
  have hId : (D.tests i).average (fun o _ =>
      (pairProjectionFieldValue (D.tests i) ((chainOfOrders o).row 0)-D.mean i-
        score (D.coeff i) ((chainOfOrders o).row 0))^2)/(S i)^2 =
      (D.tests i).average (fun o u => (F i (o,u)-Z i (o,u))^2) := by
    have hPt (o : O i) (u : Fin (D.tests i).count) :
        (F i (o,u)-Z i (o,u))^2 =
          (pairProjectionFieldValue (D.tests i) ((chainOfOrders o).row 0)-D.mean i-
            score (D.coeff i) ((chainOfOrders o).row 0))^2/(S i)^2 := by
      dsimp only [F,Z,field,score₀]
      rw [← sub_div,div_pow]
      congr 2
      ring
    simp only [hPt,PrivateRankTests.average,Window.expectation,← mul_div_assoc,
      ← sum_div,div_div,mul_comm (a := (S i)^2)]
  have hB := (div_lt_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hi))).mp (hId.trans_lt hlim)
  have hN : 0 ≤ (D.tests i).average (fun o _ =>
      (pairProjectionFieldValue (D.tests i) ((chainOfOrders o).row 0)-D.mean i-
        score (D.coeff i) ((chainOfOrders o).row 0))^2) := by
    have hf := hwi
    let G (x : Ω i) := (pairProjectionFieldValue (D.tests i) ((chainOfOrders x.1).row 0)-D.mean i-
        score (D.coeff i) ((chainOfOrders x.1).row 0))^2
    change 0 ≤ (D.tests i).average (fun o u => G (o,u))
    rw [← hAvg i G]
    exact sum_nonneg fun x _ => mul_nonneg (hf x) (sq_nonneg _)
  simpa only [abs_of_nonneg hN,abs_of_nonneg (sq_nonneg (S i))] using hB.le

end WindowRanks
