module

public import Joined.FiniteHistoryRectangle
public import Joined.HiddenPartTower
public import Joined.HiddenProductExchange

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 650000

private theorem prefix_history_mean {n k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n)
    (e : Equiv.Perm (Fin n)) (G : Row n → ℝ) :
    finiteHistoryAverage (fun _ => 1) (fun p => G (orderedPrefix p l))
      (finiteOrderHistory k) e =
    𝔼 A ∈ hiddenPartRows .contains l (orderedPrefix e k), G A := by
  classical
  have H := order_history_terminal_uniform hkl hl e G
  have hRows : hiddenPartRows .contains l (orderedPrefix e k) =
      (slice n l).filter (orderedPrefix e k ⊆ ·) := by
    ext X
    simp only [hiddenPartRows,mem_filter]
  rw [hRows,finite_history_unweighted_expect]
  exact (expect_congr (by ext X; simp only [mem_filter]) (fun _ _ => rfl)).trans H

/-- The ordered-prefix conditional mean of a terminal product-slice
test is the uniform average over the two containing sets. -/
theorem product_prefix_history_mean {n m k l k' l' : ℕ}
    (hkl : k ≤ l) (hkl' : k' ≤ l') (hl : l ≤ n) (hl' : l' ≤ m)
    (e : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin m))
    (G : Row n → Row m → ℝ) :
    finiteHistoryAverage (fun _ => 1) (fun p =>
      finiteHistoryAverage (fun _ => 1) (fun q => G (orderedPrefix p l) (orderedPrefix q l'))
        (finiteOrderHistory k') f) (finiteOrderHistory k) e =
    𝔼 A ∈ hiddenPartRows .contains l (orderedPrefix e k),
      𝔼 B ∈ hiddenPartRows .contains l' (orderedPrefix f k'), G A B := by
  have H (p : Equiv.Perm (Fin n)) :
      finiteHistoryAverage (fun _ => 1)
        (fun q => G (orderedPrefix p l) (orderedPrefix q l')) (finiteOrderHistory k') f =
      𝔼 B ∈ hiddenPartRows .contains l' (orderedPrefix f k'), G (orderedPrefix p l) B :=
    prefix_history_mean hkl' hl' f (G (orderedPrefix p l))
  rw [show (fun p => finiteHistoryAverage (fun _ => 1)
      (fun q => G (orderedPrefix p l) (orderedPrefix q l')) (finiteOrderHistory k') f) =
    (fun p => 𝔼 B ∈ hiddenPartRows .contains l' (orderedPrefix f k'), G (orderedPrefix p l) B)
      from funext H]
  exact prefix_history_mean hkl hl e
    (fun A => 𝔼 B ∈ hiddenPartRows .contains l' (orderedPrefix f k'), G A B)

private theorem containing_order_prefix_nonempty {n k l : ℕ}
    (hkl : k ≤ l) (hl : l ≤ n) (e : Equiv.Perm (Fin n)) :
    (hiddenPartRows .contains l (orderedPrefix e k)).Nonempty := by
  have hSub : orderedPrefix e k ⊆ orderedPrefix e l := fun x hx =>
    (orderedPrefix_mem e x).mpr ((orderedPrefix_mem e x).mp hx |>.trans_le hkl)
  refine ⟨orderedPrefix e l,?_⟩
  simp only [hiddenPartRows,mem_filter]
  exact ⟨mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card e hl⟩,hSub⟩

/-- The exchange-square field along an actual two-part rectangle is
dominated pointwise by the terminal exchange-square conditional mean. -/
theorem hidden_product_exchange_history_square {n m k l k' l' d e : ℕ}
    (mode : HiddenFieldMode) (hkl : k ≤ l) (hkl' : k' ≤ l') (hl : l ≤ n) (hl' : l' ≤ m)
    (hI : HiddenFieldMode.rec (motive := fun _ => Prop) (l ≤ d) (l+d ≤ n) mode)
    (hO : HiddenFieldMode.rec (motive := fun _ => Prop) (l' ≤ e) (l'+e ≤ m) mode)
    (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) (g : Row n → Row m → ℝ) :
    let F (Y : Row m) (X : Row n) :=
      𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B ∈ hiddenPartRows mode e Y, g A B
    hiddenExchangeSquares (F (orderedPrefix q k')) (orderedPrefix p k) ≤
    finiteHistoryAverage (fun _ => 1) (fun p' =>
      finiteHistoryAverage (fun _ => 1) (fun q' =>
        hiddenExchangeSquares (F (orderedPrefix q' l')) (orderedPrefix p' l))
        (finiteOrderHistory k') q) (finiteOrderHistory k) p := by
  intro F
  rw [product_prefix_history_mean hkl hkl' hl hl' p q (fun X Y => hiddenExchangeSquares (F Y) X)]
  exact (hidden_product_exchange_aggregate_tower mode hkl hkl' hI hO
    (orderedPrefix p k) (orderedPrefix q k')
    (prefix_permutation_card p (hkl.trans hl)) (prefix_permutation_card q (hkl'.trans hl'))
    (containing_order_prefix_nonempty hkl hl p) (containing_order_prefix_nonempty hkl' hl' q) g).2

private theorem abs_expect_le_expect_abs {Ω : Type*} (S : Finset Ω) (F : Ω → ℝ) :
    |𝔼 x ∈ S, F x| ≤ 𝔼 x ∈ S, |F x| := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,abs_div,abs_of_nonneg (by positivity : 0 ≤ (S.card : ℝ))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

/-- The absolute exchange-sum field along an actual two-part rectangle is
dominated pointwise by the conditional mean of the terminal absolute exchange sum. -/
theorem hidden_product_exchange_history_abs {n m k l k' l' d e : ℕ}
    (mode : HiddenFieldMode) (hkl : k ≤ l) (hkl' : k' ≤ l') (hl : l ≤ n) (hl' : l' ≤ m)
    (hI : HiddenFieldMode.rec (motive := fun _ => Prop) (l ≤ d) (l+d ≤ n) mode)
    (hO : HiddenFieldMode.rec (motive := fun _ => Prop) (l' ≤ e) (l'+e ≤ m) mode)
    (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) (g : Row n → Row m → ℝ) :
    let F (Y : Row m) (X : Row n) :=
      𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B ∈ hiddenPartRows mode e Y, g A B
    |hiddenExchangeSum (F (orderedPrefix q k')) (orderedPrefix p k)| ≤
    finiteHistoryAverage (fun _ => 1) (fun p' =>
      finiteHistoryAverage (fun _ => 1) (fun q' =>
        |hiddenExchangeSum (F (orderedPrefix q' l')) (orderedPrefix p' l)|)
        (finiteOrderHistory k') q) (finiteOrderHistory k) p := by
  intro F
  rw [product_prefix_history_mean hkl hkl' hl hl' p q (fun X Y => |hiddenExchangeSum (F Y) X|)]
  have H := (hidden_product_exchange_aggregate_tower mode hkl hkl' hI hO
    (orderedPrefix p k) (orderedPrefix q k')
    (prefix_permutation_card p (hkl.trans hl)) (prefix_permutation_card q (hkl'.trans hl'))
    (containing_order_prefix_nonempty hkl hl p) (containing_order_prefix_nonempty hkl' hl' q) g).1
  change hiddenExchangeSum (F (orderedPrefix q k')) (orderedPrefix p k) =
    𝔼 X ∈ hiddenPartRows .contains l (orderedPrefix p k),
      𝔼 Y ∈ hiddenPartRows .contains l' (orderedPrefix q k'), hiddenExchangeSum (F Y) X at H
  rw [H]
  exact (abs_expect_le_expect_abs _ _).trans
    (expect_le_expect (fun _ _ => abs_expect_le_expect_abs _ _))

end WindowRanks
