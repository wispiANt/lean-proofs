module

public import Joined.NodeOuterCount
public import Joined.NodeOuterException
public import Joined.NodeOuterTail

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_outer_charge {m N k l b : ℕ}
    (hb : 20 ≤ b) (hk : k < m) (hl : l < N) (hm : b*k ≤ m) (hn : b*l ≤ N)
    (c : Fin m → ℝ) (d : Fin N → ℝ) (C P U i s t : ℝ)
    (hc : ∑ x, c x = 0) (hd : ∑ x, d x = 0)
    (hC : ∀ x, |c x| ≤ C) (hD : ∀ x, |d x| ≤ C)
    (hs : |s*i| * (2*C) ≤ 1) (hs' : 0 ≤ s) (hP : 0 ≤ P) (hi : P ≤ |i|)
    (ht : t*C ≤ 1) (ht' : 0 ≤ t) (hC' : 0 ≤ C)
    (E H : Finset (RowPair m N)) (D : RowPair m N → ℝ)
    (hD' : ∀ Y, 0 ≤ D Y)
    (hx : ∀ X ∈ H, |(∑ x ∈ X.1, c x)+(∑ x ∈ X.2, d x)-i| ≤ 5*P)
    (he : ∀ Y ∈ E, |(∑ x ∈ Y.1, c x)+(∑ x ∈ Y.2, d x)-b*i| ≤ b*P/8)
    (hh : ∀ Y ∈ E, D Y ≤ 1/4 →
      1/(2*(b:ℝ)) ≤ density (Y.1.powersetCard k ×ˢ Y.2.powersetCard l) (· ∈ H)) :
    let a := ((b*k-k:ℕ):ℝ)/(m-(k:ℝ))
    let f := ((b*l-l:ℕ):ℝ)/(N-(l:ℝ))
    let S := productSlice m N (b*k) (b*l)
    let p := Real.exp ((s*i)^2*(a*(∑ x, c x^2) + f*(∑ x, d x^2)) - s*(b*i^2/2))
    |f-a| * U ≤ P →
    density S (· ∈ E) ≤ 4*(𝔼 Y ∈ S, D Y) + 2*b*(density (productSlice m N k l) (· ∈ H)*p +
      2*Real.exp (t^2*((l:ℝ)/N*(∑ x, d x^2)) - t*U)) := by
  intro a f S p hf
  let T := productSlice m N k l
  let Z := T.filter fun X => U < |∑ x ∈ X.2, d x|
  let F := E.filter fun Y => D Y ≤ 1/4
  have hb' : 0 < b := by omega
  have hF : density S (· ∈ E) ≤ 4*(𝔼 Y ∈ S, D Y) + density S (· ∈ F) := by
    unfold density
    rw [← expect_indicator_eq,← expect_indicator_eq,mul_expect,← expect_add_distrib]
    refine expect_le_expect fun Y _ => ?_
    by_cases h : Y ∈ E
    · simp only [h,ite_true,F,mem_filter,true_and]
      split <;> linarith [hD' Y]
    · simp only [h,ite_false,F,mem_filter,false_and]
      linarith [hD' Y]
  refine hF.trans (add_le_add le_rfl ?_)
  have h := node_outer_count (Nat.le_mul_of_pos_left k hb') (Nat.le_mul_of_pos_left l hb')
    hm hn F H Z (1/(2*b)) p (by positivity) (Real.exp_pos _).le
    (fun Y _ hy => hh Y (mem_filter.mp hy).1 (mem_filter.mp hy).2) (by
      intro X hX hhX hz
      exact node_outer_tail X c d C P U i s hb hk hl hm hn hc hd hC hD hs hs' hP hi hX
        (le_of_not_gt fun g => hz (mem_filter.mpr ⟨hX,g⟩)) (hx X hhX)
        F (fun Y hy => he Y (mem_filter.mp hy).1) hf)
  rw [one_div,div_inv_eq_mul,mul_comm _ (2*(b:ℝ))] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  have hz := node_outer_exception hk.le hl.le d C t U hC' hd hD ht ht'
  unfold density at hz ⊢
  rw [filter_mem_eq_inter,inter_eq_right.mpr (show Z ⊆ T from filter_subset _ _)]
  exact hz

end Window.Pairs
