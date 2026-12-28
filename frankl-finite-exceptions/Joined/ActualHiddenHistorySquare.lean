module

public import Joined.ChainBackwardIncrement
public import Joined.HiddenFieldCoordinates
public import Joined.HiddenProductStepLaplacian
public import Joined.HiddenProductStepSquare

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- The squared increment of an actual hidden field, conditional on
the full backward chain history. Its deletion part uses the ordered
exchange squares, and its addition part uses the outside margin. -/
theorem chain_hidden_backward_history_square {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (F : HiddenField a) (i : ℤ)
    (hI₀ : 0 < (b.K : ℤ)+i) (hI : (b.K : ℤ)+i ≤ b.m)
    (hO₀ : 0 ≤ (b.g : ℤ)-i) (hO : (b.g : ℤ)-i < b.N)
    (hFitI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.K : ℤ)+i).toNat ≤ F.insideSize)
      (((b.K : ℤ)+i).toNat+F.insideSize ≤ b.m) F.mode)
    (hFitO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.g : ℤ)-i).toNat+2 ≤ F.outsideSize)
      (((b.g : ℤ)-i).toNat+F.outsideSize+2 ≤ b.N) F.mode)
    (hF : ∀ X, |F.test X| ≤ 1) (he : F.outsideSize ≤ b.N) (p : ChainOrders b) :
    let U := orderedPrefix p.1 ((b.K : ℤ)+i).toNat
    let V := orderedPrefix p.2 ((b.g : ℤ)-i).toNat
    let δ : ℝ := HiddenFieldMode.rec (motive := fun _ => ℝ)
      ((F.outsideSize-V.card : ℕ) : ℝ) ((b.N-V.card-F.outsideSize : ℕ) : ℝ) F.mode
    let G (X : Row b.m) := F.value b (rankPairRow b hm (X,V))
    finiteHistoryAverage (fun _ => 1)
      (fun o : ChainOrders b => (F.value b ((chainOfOrders o).row (i-1))-
        F.value b ((chainOfOrders o).row i))^2) (backwardChainHistory i) p ≤
      2*(hiddenExchangeSquares G U/(2*(U.card : ℝ)*((Uᶜ.card : ℝ)+1)))+2/δ := by
  intro U V δ G
  have hUc : U.card = ((b.K : ℤ)+i).toNat := prefix_permutation_card p.1 (by omega)
  have hVc : V.card = ((b.g : ℤ)-i).toNat := prefix_permutation_card p.2 (by omega)
  have hFitI' : HiddenFieldMode.rec (motive := fun _ => Prop)
      (U.card ≤ F.insideSize) (U.card+F.insideSize ≤ b.m) F.mode := by
    rw [hUc]; exact hFitI
  have hFitO' : HiddenFieldMode.rec (motive := fun _ => Prop)
      (V.card+2 ≤ F.outsideSize) (V.card+F.outsideSize+2 ≤ b.N) F.mode := by
    rw [hVc]; exact hFitO
  rw [finite_history_unweighted_expect]
  have H := chain_backward_history_increment hm i hI₀ hI hO₀ hO p (F.value b) (fun t => t^2)
  dsimp only at H
  refine ((expect_congr (by ext x; simp only [mem_filter]) fun _ _ => rfl).trans H).le.trans ?_
  simp only [G,hidden_field_value_coordinates]
  exact hidden_product_mixed_step_square F.mode U V he hFitI' hFitO'
    (fun X Y => F.test (rankPairRow b hm (X,Y))) (fun X Y => hF _)

/-- The corresponding conditional mean increment is the deletion
Laplacian on the first observed part. -/
theorem chain_hidden_backward_history_laplacian {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (F : HiddenField a) (i : ℤ)
    (hI₀ : 0 < (b.K : ℤ)+i) (hI : (b.K : ℤ)+i ≤ b.m)
    (hO₀ : 0 ≤ (b.g : ℤ)-i) (hO : (b.g : ℤ)-i < b.N)
    (hFitI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.K : ℤ)+i).toNat ≤ F.insideSize)
      (((b.K : ℤ)+i).toNat+F.insideSize ≤ b.m) F.mode)
    (hFitO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (((b.g : ℤ)-i).toNat+1 ≤ F.outsideSize)
      (((b.g : ℤ)-i).toNat+1+F.outsideSize ≤ b.N) F.mode)
    (he : F.outsideSize ≤ b.N) (p : ChainOrders b) :
    let U := orderedPrefix p.1 ((b.K : ℤ)+i).toNat
    let V := orderedPrefix p.2 ((b.g : ℤ)-i).toNat
    let G (X : Row b.m) := F.value b (rankPairRow b hm (X,V))
    finiteHistoryAverage (fun _ => 1)
      (fun o : ChainOrders b => F.value b ((chainOfOrders o).row (i-1))-
        F.value b ((chainOfOrders o).row i)) (backwardChainHistory i) p =
      hiddenExchangeSum G U/(2*(U.card : ℝ)*((Uᶜ.card : ℝ)+1)) := by
  intro U V G
  have hUc : U.card = ((b.K : ℤ)+i).toNat := prefix_permutation_card p.1 (by omega)
  have hVc : V.card = ((b.g : ℤ)-i).toNat := prefix_permutation_card p.2 (by omega)
  have hFitI' : HiddenFieldMode.rec (motive := fun _ => Prop)
      (U.card ≤ F.insideSize) (U.card+F.insideSize ≤ b.m) F.mode := by
    rw [hUc]; exact hFitI
  have hFitO' : HiddenFieldMode.rec (motive := fun _ => Prop)
      (V.card+1 ≤ F.outsideSize) (V.card+1+F.outsideSize ≤ b.N) F.mode := by
    rw [hVc]; exact hFitO
  rw [finite_history_unweighted_expect]
  have H := chain_backward_history_increment hm i hI₀ hI hO₀ hO p (F.value b) id
  dsimp only [id_eq] at H
  refine (expect_congr (by ext x; simp only [mem_filter]) fun _ _ => rfl).trans (H.trans ?_)
  simp only [G,hidden_field_value_coordinates]
  exact hidden_product_mixed_step_laplacian F.mode U V hFitI' hFitO' he
    (fun X Y => F.test (rankPairRow b hm (X,Y)))

end WindowRanks
