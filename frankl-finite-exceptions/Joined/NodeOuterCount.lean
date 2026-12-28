module

public import Joined.NodePoolProductReveal

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_outer_count {m N k l a b : ℕ} (hk : k ≤ a) (hl : l ≤ b)
    (hm : a ≤ m) (hn : b ≤ N) (E H Z : Finset (RowPair m N)) (κ p : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p)
    (hh : ∀ U ∈ productSlice m N a b, U ∈ E →
      κ ≤ density (U.1.powersetCard k ×ˢ U.2.powersetCard l) (· ∈ H))
    (hrest : ∀ X ∈ productSlice m N k l, X ∈ H → X ∉ Z →
      density ((univ \ X.1).powersetCard (a-k) ×ˢ (univ \ X.2).powersetCard (b-l))
        (fun Y => (X.1 ∪ Y.1,X.2 ∪ Y.2) ∈ E) ≤ p) :
    density (productSlice m N a b) (· ∈ E) ≤
      (density (productSlice m N k l) (· ∈ H)*p + density (productSlice m N k l) (· ∈ Z))/κ := by
  let S := productSlice m N a b
  let T := productSlice m N k l
  let f (U X : RowPair m N) := if U ∈ E ∧ X ∈ H then (1:ℝ) else 0
  unfold density
  rw [le_div_iff₀ hκ,← expect_indicator_eq,← expect_indicator_eq,← expect_indicator_eq,expect_mul,expect_mul,← expect_add_distrib]
  refine le_trans ?_ ((node_pool_product_reveal hk hl hm hn f).trans_le ?_)
  · refine expect_le_expect fun U hU => ?_
    by_cases he : U ∈ E
    · simp only [f,he,ite_true,one_mul,true_and]
      rw [expect_indicator_eq]
      exact hh U hU he
    · exact le_trans (by simp [he] : (if U ∈ E then (1:ℝ) else 0)*κ ≤ 0)
        (expect_nonneg fun _ _ => by unfold f;split <;> norm_num)
  · refine expect_le_expect fun X hX => ?_
    let R := (univ \ X.1).powersetCard (a-k) ×ˢ (univ \ X.2).powersetCard (b-l)
    by_cases he : X ∈ H
    · by_cases hz : X ∈ Z
      · have hR : R.Nonempty := by
          obtain ⟨hu,hv⟩ := mem_product.mp hX
          exact nonempty_product.mpr ⟨powersetCard_nonempty.mpr (by
            rw [card_sdiff_of_subset (subset_univ _),(mem_powersetCard.mp hu).2,card_univ,Fintype.card_fin];omega),
            powersetCard_nonempty.mpr (by
            rw [card_sdiff_of_subset (subset_univ _),(mem_powersetCard.mp hv).2,card_univ,Fintype.card_fin];omega)⟩
        refine le_trans (b := 𝔼 _ ∈ R, (1:ℝ)) (expect_le_expect fun _ _ => ?_) ?_
        · unfold f; split <;> norm_num
        · rw [expect_const hR];simp [he,hz,hp]
      · have h := hrest X hX he hz
        simp only [f,he,hz,ite_true,ite_false,one_mul,add_zero,and_true]
        rw [expect_indicator_eq]
        exact h
    · simp only [f,he,and_false,ite_false,zero_mul,zero_add]
      simp [expect_eq_sum_div_card]; split <;> norm_num

end Window.Pairs
