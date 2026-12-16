module

public import Dow.Basic

@[expose] public section

open Finset
namespace Dow
variable {G : Type*} [DecidableEq G]

omit [DecidableEq G] in
lemma bad_count (S : Finset G) (w : G → ℕ) (a b k : ℕ)
    (hb : 0 < b) (hw : ∑ i ∈ S, w i ≤ b * k) :
    #(S.filter fun i => b < a * w i) ≤ a * k := by
  let T := S.filter fun i => b < a * w i
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    _ = ∑ _i ∈ T, b := by simp [T]
    _ ≤ ∑ i ∈ T, a * w i := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
    _ ≤ ∑ i ∈ S, a * w i := sum_le_sum_of_subset (filter_subset ..)
    _ ≤ _ := by rw [← mul_sum]; exact (Nat.mul_le_mul_left a hw).trans_eq (by ring)

lemma select_light {S : Finset G} {e w : G → ℕ} {r t m z : ℕ}
    (hm : 0 < m) (hz : 0 < z)
    (he : ∑ i ∈ S, e i ≤ m * r) (hw : ∑ i ∈ S, w i ≤ z * (4*r))
    (hsize : 64 * r * t ≤ #S) (c : G → Fin (16*r)) (hr : 0 < r) :
    ∃ T ⊆ S, #T = t ∧ (∀ i ∈ T, ∀ j ∈ T, c i = c j) ∧
      8 * (∑ i ∈ T, e i) ≤ m ∧ 8 * (∑ i ∈ T, w i) ≤ z := by
  let A := S.filter fun i => m < 8*t * e i
  let B := S.filter fun i => z < 8*t * w i
  let R := S \ (A ∪ B)
  have hc : 16*r*t ≤ #R := by
    have ha : #A ≤ 8*t*r := bad_count S e _ _ _ hm he
    have hb : #B ≤ 8*t*(4*r) := bad_count S w _ _ _ hz hw
    have h := card_le_card_sdiff_add_card (s := S) (t := A ∪ B)
    dsimp [R]
    nlinarith [card_union_le A B]
  have hex : ∃ d, t ≤ #(R.filter fun i => c i = d) := by
    by_contra! hbad
    have h := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (16*r))))
      (by exact ⟨⟨0,by omega⟩,mem_univ _⟩) (fun d _ => hbad d)
    rw [sum_card_fiberwise_eq_card_filter] at h
    simp at h
    omega
  obtain ⟨d,hd⟩ := hex
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hd
  have hR : T ⊆ R := hT.trans (filter_subset ..)
  have aux (f : G → ℕ) (n : ℕ) (hf : ∀ i ∈ T, 8*t*f i ≤ n) :
      8 * (∑ i ∈ T, f i) ≤ n := by
    by_cases h0 : t = 0
    · simp [card_eq_zero.mp (ht.trans h0)]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h0)
    have h := sum_le_sum hf
    rw [← mul_sum, sum_const, ht, smul_eq_mul] at h
    linarith
  refine ⟨T,hR.trans sdiff_subset,ht,fun i hi j hj =>
    (mem_filter.mp (hT hi)).2.trans (mem_filter.mp (hT hj)).2.symm,
    aux _ _ ?_, aux _ _ ?_⟩
  · intro i hi
    obtain ⟨hs,hn⟩ := mem_sdiff.mp (hR hi)
    exact le_of_not_gt fun h => hn (mem_union_left _ (mem_filter.mpr ⟨hs,h⟩))
  · intro i hi
    obtain ⟨hs,hn⟩ := mem_sdiff.mp (hR hi)
    exact le_of_not_gt fun h => hn (mem_union_right _ (mem_filter.mpr ⟨hs,h⟩))

end Dow
