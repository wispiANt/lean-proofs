module

public import Joined.NodePoolChernoff

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_outer_exception {m N k l : ℕ} (hk : k ≤ m) (hl : l ≤ N)
    (d : Fin N → ℝ) (C s U : ℝ) (hC : 0 ≤ C)
    (hd : ∑ x, d x = 0) (hD : ∀ x, |d x| ≤ C) (hs : s * C ≤ 1) (hs' : 0 ≤ s) :
    density (productSlice m N k l) (fun X => U < |∑ x ∈ X.2, d x|) ≤
      2*Real.exp (s^2*((l:ℝ)/N*(∑ x, d x^2)) - s*U) := by
  let S := productSlice m N k l
  let W (X : RowPair m N) := ∑ x ∈ X.2, d x
  let E := S.filter fun X => U < W X
  let F := S.filter fun X => W X < -U
  have h := node_pool_chernoff hk hl (fun _ => 0) d C s (s*U) (by simp) hd
    (fun _ => by simpa using hC) hD (by rwa [abs_of_nonneg hs']) E (by
      intro X _ hX
      simpa using mul_le_mul_of_nonneg_left (mem_filter.mp hX).2.le hs')
  have g := node_pool_chernoff hk hl (fun _ => 0) d C (-s) (s*U) (by simp) hd
    (fun _ => by simpa using hC) hD (by rwa [abs_neg,abs_of_nonneg hs']) F (by
      intro X _ hX
      have hw : W X < -U := (mem_filter.mp hX).2
      simp only [sum_const_zero,zero_add,neg_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith : U ≤ -W X) hs')
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,mul_zero,
    zero_add,neg_sq] at h g
  rw [two_mul]
  refine le_trans ?_ (add_le_add h g)
  unfold density
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro X hx
  obtain ⟨hx,hw⟩ := mem_filter.mp hx
  rcases lt_abs.mp hw with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,mem_filter.mpr ⟨hx,h⟩⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,mem_filter.mpr ⟨hx,by unfold W;linarith⟩⟩)

end Window.Pairs
