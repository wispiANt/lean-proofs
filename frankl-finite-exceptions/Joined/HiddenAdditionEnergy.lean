module

public import Joined.HiddenPartAdditionBound
public import Joined.HiddenProductUniformDrift
public import Joined.OrderPrefixTransitions

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Averaging the actual one-label field variance over the ordered
prefix costs the unconditional hidden second moment divided by the
unobserved margin. -/
theorem hidden_addition_energy {n d k : ℕ} (mode : HiddenFieldMode) (hd : d ≤ n)
    (hk : k < n) (hRoom : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k+2 ≤ d) (k+d+2 ≤ n) mode) (g : Row n → ℝ) :
    let F (X : Row n) := 𝔼 A ∈ hiddenPartRows mode d X, g A
    let δ : ℝ := HiddenFieldMode.rec (motive := fun _ => ℝ)
      ((d-k : ℕ) : ℝ) ((n-k-d : ℕ) : ℝ) mode
    (𝔼 p : Equiv.Perm (Fin n), (F (orderedPrefix p (k+1))-F (orderedPrefix p k))^2) ≤
      (𝔼 A ∈ slice n d, (g A)^2)/δ := by
  classical
  intro F δ
  let w (_ : Equiv.Perm (Fin n)) : ℝ := 1
  let D (p : Equiv.Perm (Fin n)) := (F (orderedPrefix p (k+1))-F (orderedPrefix p k))^2
  let h := finiteOrderHistory (n := n) k
  have hMean : (𝔼 p : Equiv.Perm (Fin n), D p) =
      𝔼 p : Equiv.Perm (Fin n), finiteHistoryAverage w D h p := by
    have H := finite_history_average_integral w D h (fun _ => zero_le_one) (fun _ => True)
    simp only [if_true,w,one_mul] at H
    simp only [expect_eq_sum_div_card,w,H]
  have hPoint (p : Equiv.Perm (Fin n)) :
      finiteHistoryAverage w D h p ≤ (𝔼 A ∈ hiddenPartRows mode d (orderedPrefix p k), (g A)^2)/δ := by
    let X := orderedPrefix p k
    have hX : X.card = k := prefix_permutation_card p hk.le
    unfold w h
    rw [finite_history_unweighted_expect]
    let G (Y : Row n) := (F Y-F X)^2
    have hFiber (q : Equiv.Perm (Fin n)) (hq : q ∈ univ.filter (fun q => finiteOrderHistory k q = finiteOrderHistory k p)) :
        D q = G (orderedPrefix q (k+1)) := by
      have hHist := (mem_filter.mp hq).2
      have hSet := prefix_eq_of_history_eq hHist
      simp only [D,G,X,hSet]
    rw [expect_congr (by ext q; simp only [mem_filter]) (fun q hq => hFiber q (mem_filter.mpr (mem_filter.mp hq))),ordered_prefix_history_addition_law hk p G]
    have hXRoom : HiddenFieldMode.rec (motive := fun _ => Prop)
        (X.card+2 ≤ d) (X.card+d+2 ≤ n) mode := by rw [hX]; exact hRoom
    have H := hidden_part_addition_square_bound mode X g hd hXRoom
    dsimp only at H
    rw [hX] at H
    exact H
  have hFit : HiddenFieldMode.rec (motive := fun _ => Prop) (k ≤ d) (k+d ≤ n) mode := by
    cases mode <;> simp only [HiddenFieldMode.rec] at hRoom ⊢ <;> omega
  rw [hMean]
  refine (expect_le_expect (fun p _ => hPoint p)).trans_eq ?_
  rw [← expect_div]
  have H := uniform_order_prefix hk.le
    (fun X : Row n => 𝔼 A ∈ hiddenPartRows mode d X, (g A)^2)
  rw [H,hidden_part_uniform_marginal mode hFit (fun A => (g A)^2)]

end WindowRanks
