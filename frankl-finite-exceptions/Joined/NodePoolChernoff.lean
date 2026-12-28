module

public import Joined.Bernstein
public import Joined.Tree.PoolConditioning

@[expose] public section

open WindowSlices LastTools
open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_pool_chernoff {m N k l : ℕ} (hk : k ≤ m) (hl : l ≤ N)
    (c : Fin m → ℝ) (d : Fin N → ℝ) (B s y : ℝ)
    (hc : ∑ x, c x = 0) (hd : ∑ x, d x = 0)
    (hC : ∀ x, |c x| ≤ B) (hD : ∀ x, |d x| ≤ B) (hs : |s| * B ≤ 1)
    (E : Finset (RowPair m N))
    (he : ∀ X ∈ productSlice m N k l, X ∈ E →
      y ≤ s*((∑ x ∈ X.1, c x) + ∑ x ∈ X.2, d x)) :
    density (productSlice m N k l) (· ∈ E) ≤
      Real.exp (s^2*((k:ℝ)/m*(∑ x, c x^2) + (l:ℝ)/N*(∑ x, d x^2)) - y) := by
  have hf {n j : ℕ} (f : Fin n → ℝ) (hj : j ≤ n) (h : ∑ x, f x = 0)
      (hb : ∀ x, |f x| ≤ B) :
      (𝔼 X ∈ slice n j, Real.exp (s*∑ x ∈ X, f x)) ≤
        Real.exp (s^2*((j:ℝ)/n*(∑ x, f x^2))) := by
    have ha := score_bernstein_mgf (by simpa using hj : j ≤ (univ : Finset (Fin n)).card)
      h (fun x _ => hb x) hs
    simpa only [smean,slice,card_univ,Fintype.card_fin] using ha
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_add,Real.exp_add]
  have h := expect_indicator_eq (productSlice m N k l) (· ∈ E)
  unfold density
  rw [← h,expect_mul]
  apply le_trans _ (mul_le_mul (hf c hk hc hC) (hf d hl hd hD)
    (expect_nonneg (fun _ _ => (Real.exp_pos _).le)) (Real.exp_pos _).le)
  rw [expect_mul_expect,← expect_product']
  apply expect_le_expect
  intro X hx
  rw [← Real.exp_add,← mul_add]
  split
  · next h => rw [one_mul]; exact Real.exp_le_exp.mpr (he X hx h)
  · rw [zero_mul]; exact (Real.exp_pos _).le

end Window.Pairs
