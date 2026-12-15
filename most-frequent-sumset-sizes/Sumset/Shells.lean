module

public import Sumset.Zeros

@[expose] public section

open Finset
namespace Sumsets.Packing

variable {k h : ℕ}

private lemma face (hk : 2 ≤ k) (r : ℤ) (i : Fin k) (a : ℤ) :
    (((box k r).filter fun u => u i = a ∧ ∑ j, u j = 0).card) ≤
      (Icc (-r) r).card^(k-2) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : Fin k, j ≠ i := by
    have h : (univ.erase i).Nonempty := card_pos.mp (by simp; omega)
    obtain ⟨j,hj⟩ := h
    exact ⟨j,ne_of_mem_erase hj⟩
  let S := Function.update (fun _ : Fin k => Icc (-r) r) i {a}
  refine le_trans (card_le_card ?_) ((card_filter_dot_eq_zero_le
    (fun _ => (1 : ℤ)) j one_ne_zero S).trans ?_)
  · intro u hu
    obtain ⟨hu,hi,hs⟩ := mem_filter.mp hu
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr ?_,by simp [dot,hs]⟩
    intro l
    by_cases he : l = i
    · simp [S,he,hi]
    · simpa only [S,Function.update_of_ne he] using Fintype.mem_piFinset.mp hu l
  · have hi : i ∈ univ.erase j := mem_erase.mpr ⟨hj.symm,mem_univ _⟩
    rw [← mul_prod_erase _ _ hi,show (S i).card = 1 by simp [S],one_mul]
    have e : (∏ l ∈ (univ.erase j).erase i, (S l).card) =
        ∏ _l ∈ (univ.erase j).erase i, (Icc (-r) r).card := by
      exact prod_congr rfl fun l hl => by rw [show S l = _ from Function.update_of_ne
        (ne_of_mem_erase hl) {a} (fun _ => Icc (-r) r)]
    rw [e,prod_const,card_erase_of_mem hi,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    exact le_rfl

def B (k : ℕ) : ℤ := k * 2 * (3:ℤ)^(k-2)

lemma shell_bound (hk : 2 ≤ k) (s : Finset (Row k)) (hs : ∀ u ∈ s, short h u)
    {r : ℤ} (hr : 1 ≤ r) :
    ((s.filter fun u => radius u = r).card : ℤ) ≤ B k * r^(k-2) := by
  let F := fun i : Fin k => fun a : ℤ =>
    (box k r).filter fun u => u i = a ∧ ∑ j, u j = 0
  let G := fun i => F i r ∪ F i (-r)
  have H : (s.filter fun u => radius u = r) ⊆ univ.biUnion G := by
    intro u hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    obtain ⟨i,hi⟩ := pivot _ (hs u hu).1
    have hb := (mem_box (show 0 ≤ r by omega)).mpr he.le
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_union.mpr ?_⟩
    rcases le_total 0 (u i) with h|h
    · rw [abs_of_nonneg h] at hi
      exact Or.inl (mem_filter.mpr ⟨hb,hi.trans he,(hs u hu).2.2⟩)
    · rw [abs_of_nonpos h] at hi
      exact Or.inr (mem_filter.mpr ⟨hb,by omega,(hs u hu).2.2⟩)
  have hG (i : Fin k) (_ : i ∈ univ) : (G i).card ≤ 2*(Icc (-r) r).card^(k-2) := by
    rw [two_mul]
    exact (card_union_le _ _).trans (add_le_add (face hk r i r) (face hk r i (-r)))
  have hc := Int.ofNat_le.mpr ((card_le_card H).trans (card_biUnion_le_card_mul _ _ _ hG))
  rw [card_univ,Fintype.card_fin,Int.card_Icc] at hc
  push_cast at hc
  apply hc.trans
  unfold B
  rw [mul_assoc _ ((3:ℤ)^_),← mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by omega) _) (by positivity)) (by positivity)

lemma shells (hk : 4 ≤ k) (s : Finset (Row k)) (hs : ∀ u ∈ s, short h u)
    (f : Row k → ℤ) {A : ℤ} (ha : 0 ≤ A) {t : ℕ} (ht : t ≤ 2)
    (hf : ∀ u ∈ s, radius u ^ t * f u ≤ A) :
    ∑ u ∈ s, f u ≤ B k * (h:ℤ)^(k-1-t) * A := by
  have hb : 0 ≤ B k := by unfold B; positivity
  have hm (u) (hu : u ∈ s) : radius u ∈ Icc 1 (h:ℤ) :=
    mem_Icc.mpr ⟨(hs u hu).1,(hs u hu).2.1⟩
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _r ∈ Icc 1 (h:ℤ), B k * (h:ℤ)^(k-2-t) * A := by
      apply sum_le_sum
      intro r hr
      obtain ⟨hr,rh⟩ := mem_Icc.mp hr
      have hr' : 0 < r := hr
      apply le_of_mul_le_mul_left _ (show 0 < r^t by positivity)
      rw [mul_sum]
      calc
        _ ≤ ∑ _u ∈ s.filter (fun u => radius u = r), A := by
          apply sum_le_sum
          intro u hu
          obtain ⟨hu,he⟩ := mem_filter.mp hu
          rw [← he]
          exact hf u hu
        _ ≤ B k * r^(k-2) * A := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (shell_bound (by omega) s hs hr) ha
        _ = r^t * (B k * r^(k-2-t) * A) := by
          conv_lhs => rw [show k-2 = t+(k-2-t) by omega,pow_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr'.le rh _) hb) ha) (by positivity)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_Icc_one,show k-1-t = k-2-t+1 by omega,pow_succ]
      ring

end Sumsets.Packing
