module

public import Joined.Tree.DeletedRejectionLinear

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 700000 in
/-- A single density bound for the original rank and the next reduced
rank supplies all three link budgets in the shifted linear estimate.
The loss depends on the inside deletion size and the outside room. -/
theorem deleted_linear_density_budget {n : ℕ}
    (A D B : Row n) (F : Family n) (hF : Shifted F)
    (hAD : Disjoint A D) (hB : Disjoint (A∪D) B) (hD : D.Nonempty)
    (hmin : ∀ z ∈ D, ∀ x ∈ A, z < x) (horder : ∀ x ∈ A, ∀ y ∈ B, x < y)
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hkA : k < A.card) (hlB : l < B.card)
    (hsmall : 2*k*D.card ≤ (A∪D).card) (hroom : 2*l ≤ B.card)
    (C d : ℝ) (hC : 2 ≤ C) (hd : 0 ≤ d) (hd₁ : C*d ≤ 1)
    (hsize : 2*(A.card : ℝ) ≤ C*D.card*k)
    (hmass : (𝔼 XY ∈ A.powersetCard k ×ˢ B.powersetCard l,
      if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0) ≤ d)
    (hinside : (𝔼 XY ∈ (A∪D).powersetCard k ×ˢ B.powersetCard l,
      if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0) ≤ d)
    (houtside : (𝔼 XY ∈ A.powersetCard (k+1) ×ˢ B.powersetCard (l-1),
      if XY.1∪XY.2 ∉ F then (1 : ℝ) else 0) ≤ d)
    (a b : Fin n → ℝ) (ha : ∑ x ∈ A, a x = 0) (hb : ∑ y ∈ B, b y = 0)
    (haV : (k : ℝ)/A.card*(∑ x ∈ A, (a x)^2) ≤ 1)
    (hbV : (l : ℝ)/B.card*(∑ y ∈ B, (b y)^2) ≤ 1) :
    |𝔼 XY ∈ A.powersetCard k ×ˢ B.powersetCard l,
      if XY.1∪XY.2 ∉ F then (∑ x ∈ XY.1, a x)+(∑ y ∈ XY.2, b y) else 0| ≤
      2*Real.sqrt 20*(C*d)^(5/8 : ℝ) := by
  have hD₀ : (0 : ℝ) < D.card := by exact_mod_cast card_pos.mpr hD
  have hA₀ : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have hB₀ : (0 : ℝ) < B.card := by exact_mod_cast (show 0 < B.card by omega)
  have hr : (B.card : ℝ) ≤ 2*((B.card-(l-1) : ℕ) : ℝ) := by
    exact_mod_cast (show B.card ≤ 2*(B.card-(l-1)) by omega)
  have hr₀ : (0 : ℝ) < ((B.card-(l-1) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < B.card-(l-1) by omega)
  refine deleted_rejection_linear_correlation A D B F hF hAD hB hD hmin horder k l hk hl hkA hlB
    hsmall (C*d) (mul_nonneg (by linarith only [hC]) hd) hd₁ ?_ ?_ ?_ a b ha hb haV hbV
  · exact hmass.trans (le_mul_of_one_le_left hd (by linarith only [hC]))
  · refine (mul_le_mul_of_nonneg_left hinside (by positivity)).trans ?_
    have h := (div_le_div_iff₀ hD₀ hA₀).mpr (show (2 : ℝ)*A.card ≤ ((k : ℝ)*C)*D.card by
      convert hsize using 1 <;> ring)
    exact (mul_le_mul_of_nonneg_right h hd).trans_eq (by ring)
  · refine (mul_le_mul_of_nonneg_left houtside (by positivity)).trans ?_
    have h : (l : ℝ)/((B.card-(l-1) : ℕ) : ℝ) ≤ 2*((l : ℝ)/B.card) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hr₀ hB₀).mpr
      exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg l)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right h hd).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ (l : ℝ)/B.card)) hd).trans_eq (by ring))

end WindowTree
