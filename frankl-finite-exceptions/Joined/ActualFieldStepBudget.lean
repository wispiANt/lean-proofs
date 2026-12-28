module

public import Joined.ActualHiddenHistorySquare
public import Joined.RoundingFieldBudget

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- The actual summed field along the backward chain spends the
absolute exchange budget and, for the second moment, one outside
addition budget for each field. A bound on the rectangle envelopes
can be used at every history. -/
theorem chain_hidden_sum_backward_step_budget {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) {J : Type*} [Fintype J] (F : J → HiddenField a) (i : ℤ)
    (hI₀ : 0 < (b.K : ℤ)+i) (hI : (b.K : ℤ)+i ≤ b.m)
    (hO₀ : 0 ≤ (b.g : ℤ)-i) (hO : (b.g : ℤ)-i < b.N)
    (hFitI : ∀ j, HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.K : ℤ)+i).toNat ≤ (F j).insideSize)
      (((b.K : ℤ)+i).toNat+(F j).insideSize ≤ b.m) (F j).mode)
    (hFitO : ∀ j, HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.g : ℤ)-i).toNat+2 ≤ (F j).outsideSize)
      (((b.g : ℤ)-i).toNat+(F j).outsideSize+2 ≤ b.N) (F j).mode)
    (hF : ∀ j X, |(F j).test X| ≤ 1) (he : ∀ j, (F j).outsideSize ≤ b.N)
    (p : ChainOrders b) (B C : J → ℝ) (D δ : ℝ) (hD : 0 < D) (hδ : 0 < δ) :
    let U := orderedPrefix p.1 ((b.K : ℤ)+i).toNat
    let V := orderedPrefix p.2 ((b.g : ℤ)-i).toNat
    let G (j : J) (X : Row b.m) := (F j).value b (rankPairRow b hm (X,V))
    let L (j : J) : ℝ := HiddenFieldMode.rec (motive := fun _ => ℝ)
      (((F j).outsideSize-V.card : ℕ) : ℝ)
      ((b.N-V.card-(F j).outsideSize : ℕ) : ℝ) (F j).mode
    let f (X : Row a.n) := ∑ j, (F j).value b X
    let step (o : ChainOrders b) := f ((chainOfOrders o).row (i-1))-f ((chainOfOrders o).row i)
    D ≤ 2*(U.card : ℝ)*((Uᶜ.card : ℝ)+1) →
    (∀ j, δ ≤ L j) →
    (∀ j, |hiddenExchangeSum (G j) U| ≤ B j) →
    (∀ j, hiddenExchangeSquares (G j) U ≤ C j) →
    |finiteHistoryAverage (fun _ => 1) step (backwardChainHistory i) p| ≤ (∑ j, B j)/D ∧
    finiteHistoryAverage (fun _ => 1) (fun o => (step o)^2) (backwardChainHistory i) p ≤
      (Fintype.card J : ℝ)*(2*(∑ j, C j)/D+2*(Fintype.card J : ℝ)/δ) := by
  classical
  intro U V G L f step hDep hMargin hB hC
  let den := 2*(U.card : ℝ)*((Uᶜ.card : ℝ)+1)
  have hDen : 0 < den := hD.trans_le hDep
  let d (j : J) (o : ChainOrders b) :=
    (F j).value b ((chainOfOrders o).row (i-1))-(F j).value b ((chainOfOrders o).row i)
  have hStep (o : ChainOrders b) : step o = ∑ j, d j o := by
    dsimp only [step,f,d]
    rw [sum_sub_distrib]
  have hOne (j : J) :
      |finiteHistoryAverage (fun _ => 1) (d j) (backwardChainHistory i) p| ≤ B j/D := by
    have hFitO' : HiddenFieldMode.rec (motive := fun _ => Prop)
        (((b.g : ℤ)-i).toNat+1 ≤ (F j).outsideSize)
        (((b.g : ℤ)-i).toNat+1+(F j).outsideSize ≤ b.N) (F j).mode := by
      have H := hFitO j
      generalize (F j).mode = mode at H ⊢
      cases mode <;> dsimp only [HiddenFieldMode.rec] at H ⊢ <;> omega
    have H : finiteHistoryAverage (fun _ => 1) (d j) (backwardChainHistory i) p =
        hiddenExchangeSum (G j) U/den :=
      chain_hidden_backward_history_laplacian hm (F j) i hI₀ hI hO₀ hO
        (hFitI j) hFitO' (he j) p
    rw [H,abs_div,abs_of_pos hDen]
    exact (div_le_div_of_nonneg_right (hB j) hDen.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hB j)) hD hDep)
  have hTwo (j : J) :
      finiteHistoryAverage (fun _ => 1) (fun o => (d j o)^2) (backwardChainHistory i) p ≤
        2*(C j/D)+2/δ := by
    have H : finiteHistoryAverage (fun _ => 1) (fun t => (d j t)^2) (backwardChainHistory i) p ≤
        2*(hiddenExchangeSquares (G j) U/den)+2/L j :=
      chain_hidden_backward_history_square hm (F j) i hI₀ hI hO₀ hO
        (hFitI j) (hFitO j) (hF j) (he j) p
    refine H.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      (div_le_div_of_nonneg_left (by norm_num) hδ (hMargin j)))
    apply (div_le_div_of_nonneg_right (hC j) hDen.le).trans
    have hN : 0 ≤ hiddenExchangeSquares (G j) U := sum_nonneg fun _ _ => sq_nonneg _
    exact div_le_div_of_nonneg_left (hN.trans (hC j)) hD hDep
  have H := finite_uniform_field_step_budget (backwardChainHistory i) p d _ _ hOne hTwo
  rw [show step = fun o => ∑ j, d j o from funext hStep]
  simp only [sum_add_distrib,← mul_sum,← sum_div,sum_const,card_univ,nsmul_eq_mul] at H ⊢
  exact ⟨H.1,H.2.trans_eq (by ring)⟩

end WindowRanks
