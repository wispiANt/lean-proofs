module

public import Mathlib.Tactic

@[expose] public section

open Finset
namespace Window.Pairs

private theorem chain_sum {ι : Type*} (b : ι → ℕ) (s : Finset ι)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ≤ b j → 5*b i ≤ 4*b j)
    (q : ℝ) (hq : 0 < q) (h : ∀ i ∈ s, q ≤ b i) :
    (∑ i ∈ s, q / b i) ≤ 5 := by
  classical
  induction s using Finset.strongInductionOn generalizing q with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image s b hs
      have hb := hq.trans_le (h i hi)
      let m := 5 * (b i : ℝ) / 4
      have hm : 0 < m := by unfold m; positivity
      have hsmall : ∀ j ∈ s.erase i, m ≤ b j := by
        intro j hj
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
        rw [mul_comm (b j : ℝ)]
        exact_mod_cast sep i hi j hj' (Ne.symm hne) (hmin j hj')
      have ht := ih (s.erase i) (erase_ssubset hi)
        (fun j hj k hk => sep j (mem_of_mem_erase hj) k (mem_of_mem_erase hk)) m hm hsmall
      have he : (∑ j ∈ s.erase i, q / b j) =
          (q/m) * ∑ j ∈ s.erase i, m / b j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_div_assoc, div_mul_cancel₀ _ hm.ne']
      rw [← add_sum_erase s _ hi, he]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity))).trans ?_
      have hq' : q/m ≤ 4/5 := (div_le_iff₀ hm).mpr (by unfold m; linarith [h i hi])
      linarith [(div_le_one hb).mpr (h i hi)]
    · simp [not_nonempty_iff_eq_empty.mp hs]

theorem artificial_row_charge {ι α : Type*} [DecidableEq α]
    (nodes : Finset ι) (rows : Finset α) (block : ι → Finset α)
    (cost : ι → ℝ) (q H : ℝ) (hq : 0 < q) (hH : 0 ≤ H)
    (hsub : ∀ i ∈ nodes, block i ⊆ rows)
    (hsize : ∀ i ∈ nodes, q ≤ (block i).card)
    (hsep : ∀ x ∈ rows, ∀ i ∈ nodes, x ∈ block i → ∀ j ∈ nodes, x ∈ block j →
      i ≠ j → (block i).card ≤ (block j).card → 5*(block i).card ≤ 4*(block j).card)
    (hc : ∀ i ∈ nodes, cost i / (block i).card ≤ H * (q / (block i).card)) :
    (∑ i ∈ nodes, cost i) ≤ rows.card * (5*H) := by
  classical
  let b (i : ι) := (block i).card
  let f (i : ι) (x : α) := if x ∈ block i then cost i / b i else 0
  have hrow (x) (hx : x ∈ rows) : (∑ i ∈ nodes, f i x) ≤ 5 * H := by
    let s := nodes.filter (fun i => x ∈ block i)
    have ht := chain_sum b s (fun i hi j hj =>
      hsep x hx i (mem_filter.mp hi).1 (mem_filter.mp hi).2 j
        (mem_filter.mp hj).1 (mem_filter.mp hj).2) q hq
        (fun i hi => hsize i (mem_filter.mp hi).1)
    unfold f
    rw [← sum_filter, mul_comm (5 : ℝ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hH)
    rw [mul_sum]
    exact sum_le_sum fun i hi => hc i (mem_filter.mp hi).1
  have hnode (i) (hi : i ∈ nodes) : cost i = ∑ x ∈ rows, f i x := by
    have hb : 0 < (b i : ℝ) := hq.trans_le (hsize i hi)
    unfold f
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub i hi), sum_const,
      nsmul_eq_mul]
    exact (mul_div_cancel₀ _ hb.ne').symm
  rw [sum_congr rfl hnode, sum_comm]
  exact (sum_le_sum hrow).trans_eq (by rw [sum_const, nsmul_eq_mul])

end Window.Pairs
