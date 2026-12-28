module

public import Joined.Recover.MedianWeights

@[expose] public section

open Finset

namespace Window.Recover

set_option maxHeartbeats 900000 in
/-- Total label weight is bounded by the grid span and any displacement
of the reference width below its first prefix. -/
theorem prefix_weight_volume {n m lo hi r : ℕ} (hm : m ≤ n) (hM : m ≤ hi)
    (hlo : lo ≤ m+r) (G : Finset ℕ) (hG : ∀ j ∈ G, lo ≤ j ∧ j ≤ hi)
    (p : G → ℝ) (hp : ∀ j, 0 ≤ p j) (hP : (∑ j, p j)=1) :
    (∑ x : Fin m, leftPrefixWeight G p x.val) +
      (∑ x : Fin (n-m), rightPrefixWeight G p (m+x.val)) ≤ (hi-lo+r : ℕ) := by
  classical
  have hl (x : Fin m) : x.val < lo → leftPrefixWeight G p x.val=0 := by
    intro hx
    unfold leftPrefixWeight
    apply sum_eq_zero
    intro j _
    rw [ite_eq_right (not_le.mpr (hx.trans_le (hG _ j.2).1))]
  have hr (x : Fin (n-m)) : hi ≤ m+x.val → rightPrefixWeight G p (m+x.val)=0 := by
    intro hx
    unfold rightPrefixWeight
    apply sum_eq_zero
    intro j _
    rw [ite_eq_right (not_lt_of_ge ((hG _ j.2).2.trans hx))]
  have hL : ∑ x : Fin m, leftPrefixWeight G p x.val ≤ (m-lo : ℕ) := by
    have hh : ∀ x : Fin m, leftPrefixWeight G p x.val ≤ if lo ≤ x.val then 1 else 0 := by
      intro x
      by_cases hx : lo ≤ x.val
      · rw [ite_eq_left hx]
        exact (prefix_weight_unit G p hp hP _).1.2
      · rw [ite_eq_right hx,hl x (lt_of_not_ge hx)]
    refine (sum_le_sum (fun x _ => hh x)).trans ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have he : (univ : Finset (Fin m)).filter (fun x => lo ≤ x.val) = (initialSegment m lo)ᶜ := by
      ext x
      simp [mem_initialSegment,not_lt]
    rw [he,card_compl,Fintype.card_fin]
    by_cases hlo : lo ≤ m
    · rw [card_initialSegment hlo]
    · have hh : initialSegment m lo=univ := by
        ext x
        simp only [mem_initialSegment,mem_univ,iff_true]
        exact x.isLt.trans_le (le_of_not_ge hlo)
      rw [hh,card_univ,Fintype.card_fin,Nat.sub_self,Nat.sub_eq_zero_of_le (le_of_not_ge hlo)]
  have hR : ∑ x : Fin (n-m), rightPrefixWeight G p (m+x.val) ≤ (hi-m : ℕ) := by
    have hh : ∀ x : Fin (n-m), rightPrefixWeight G p (m+x.val) ≤
        if x.val < hi-m then 1 else 0 := by
      intro x
      by_cases hx : x.val < hi-m
      · rw [ite_eq_left hx]
        exact (prefix_weight_unit G p hp hP _).2.2
      · rw [ite_eq_right hx,hr x (by omega)]
    refine (sum_le_sum (fun x _ => hh x)).trans ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    change ((initialSegment (n-m) (hi-m)).card : ℝ) ≤ (hi-m : ℕ)
    by_cases hx : hi-m ≤ n-m
    · rw [card_initialSegment hx]
    · exact_mod_cast (card_le_univ _).trans (by simp; omega)
  exact (add_le_add hL hR).trans (by
    exact_mod_cast (show m-lo+(hi-m) ≤ hi-lo+r by omega))

end Window.Recover
