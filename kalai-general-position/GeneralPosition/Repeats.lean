module

public import GeneralPosition.Incidence

@[expose] public section

open Finset Classical
namespace Cascade.Binary
noncomputable section
variable {α β : Type} {I : Finset α} {T : Finset β}
  {s D : ℕ} {drop : α → Finset β}

theorem Design.restrict (h : Design I T drop s D) {J : Finset α} (hj : J ⊆ I) :
    Design J T drop s D :=
  ⟨fun i hi => h.sub i (hj hi),fun i hi => h.size i (hj hi),h.cap,fun a b hn =>
    (card_le_card (filter_subset_filter _ hj)).trans (h.pairs a b hn)⟩

theorem Design.total (h : Design I T drop s D) :
    (s+1)*I.card ≤ hits I drop T := by
  rw [mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [inter_eq_left.mpr (h.sub i hi)]
  exact h.size i hi

theorem Design.split (h : Design I T drop s D) (A : Finset β) :
    (s+1)*I.card ≤ hits I drop A + hits I drop (T \ A) := by
  apply h.total.trans
  unfold hits
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [inter_eq_left.mpr (h.sub i hi)]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro y hy
  by_cases hy' : y ∈ A
  · exact mem_union_left _ (mem_inter.mpr ⟨hy,hy'⟩)
  exact mem_union_right _ (mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨h.sub i hi hy,hy'⟩⟩)

def repeats (I : Finset α) (T : Finset β) (drop : α → Finset β) :=
  T.filter fun b => 2 ≤ (I.filter fun i => b ∈ drop i).card

theorem Design.repeated (h : Design I T drop s D) (hs : 7 ≤ s)
    (hu : 5*D ≤ 3*s*I.card) :
    D ≤ 16*(repeats I T drop).card^2 := by
  let A := repeats I T drop
  have hbad : hits I drop (T \ A) ≤ T.card := by
    rw [hits_swap]
    apply le_trans _ (card_le_card (sdiff_subset (s := T) (t := A)))
    conv_rhs => rw [← mul_one (T \ A).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro b hb
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hb
    exact Nat.le_of_lt_succ (not_le.mp (fun h => hn (mem_filter.mpr ⟨ht,h⟩)))
  have ht : 5*T.card ≤ 3*(s+1)*I.card := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < s)
    linarith only [h.cap,Nat.mul_le_mul_left (s+1) hu]
  have hp : D ≤ (s+1)*I.card := by
    rw [add_mul,one_mul]
    linarith only [hu,Nat.zero_le (s*I.card),Nat.zero_le I.card]
  apply hp.trans
  apply h.many
  have hh := h.split A
  have := Nat.mul_le_mul_right I.card hs
  change (s+1)*I.card ≤ 4*(hits I drop A-I.card)
  have hh' : (s+1)*I.card+4*I.card ≤ 4*hits I drop A := by
    linarith only [hh,hbad,ht,this,Nat.zero_le I.card]
  omega

theorem repeat_pair {b : β} (hb : b ∈ repeats I T drop) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ b ∈ drop i ∧ b ∈ drop j := by
  obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp (mem_filter.mp hb).2
  exact ⟨i,(mem_filter.mp hi).1,j,(mem_filter.mp hj).1,hn,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩

end
end Cascade.Binary
