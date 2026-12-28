module

public import Joined.NodeComplementMgf

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_remainder_tail {m N k l : ℕ} (X : RowPair m N)
    (c : Fin m → ℝ) (d : Fin N → ℝ) (C s y : ℝ)
    (hk : k ≤ m-X.1.card) (hl : l ≤ N-X.2.card) (hx : X.1.card < m) (hw : X.2.card < N)
    (hc : ∑ x, c x = 0) (hd : ∑ x, d x = 0)
    (hb : ∀ x, |c x| ≤ C) (he : ∀ x, |d x| ≤ C) (hs : |s| * (2*C) ≤ 1)
    (E : Finset (RowPair m N)) :
    let a := (k:ℝ)/(m-(X.1.card:ℝ))
    let b := (l:ℝ)/(N-(X.2.card:ℝ))
    let S := (univ \ X.1).powersetCard k ×ˢ (univ \ X.2).powersetCard l
    (∀ Y ∈ S, (X.1 ∪ Y.1,X.2 ∪ Y.2) ∈ E →
      y ≤ s*((∑ x ∈ Y.1, c x) + a*(∑ x ∈ X.1, c x) +
        ((∑ x ∈ Y.2, d x) + b*(∑ x ∈ X.2, d x)))) →
    density S (fun Y => (X.1 ∪ Y.1,X.2 ∪ Y.2) ∈ E) ≤
      Real.exp (s^2*(a*(∑ x, c x^2) + b*(∑ x, d x^2)) - y) := by
  intro a b S h
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_add,Real.exp_add]
  unfold density
  rw [← expect_indicator_eq,expect_mul]
  apply le_trans _ (mul_le_mul (node_complement_mgf X.1 c C s hk hx hc hb hs)
    (node_complement_mgf X.2 d C s hl hw hd he hs)
    (expect_nonneg (fun _ _ => (Real.exp_pos _).le)) (Real.exp_pos _).le)
  rw [expect_mul_expect,← expect_product']
  apply expect_le_expect
  intro Y hy
  rw [← Real.exp_add,← mul_add]
  split
  · next hy' => rw [one_mul]; exact Real.exp_le_exp.mpr (h Y hy hy')
  · rw [zero_mul]; exact (Real.exp_pos _).le

end Window.Pairs
