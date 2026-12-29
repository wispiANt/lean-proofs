module

public import GeneralPosition.Pairs

@[expose] public section

open Finset
namespace Cascade
variable {α β ι : Type} [DecidableEq α] [DecidableEq β]

theorem private_loss (c a b : ℕ) (h : a+b = c+1) :
    c*(c+1) ≤ a*(a-1) + 2*c*b := by
  rw [Nat.mul_sub_one]
  by_cases hb : b = 0
  · subst b; simp at h; rw [← Nat.mul_sub_one,h]; simp [mul_comm]
  have he : c*(c+1)+a+b*(b-1) = a*a+2*c*b := by
    rw [Nat.mul_sub_one]
    have hh := Nat.mul_le_mul_left b (show 1 ≤ b by omega)
    rw [mul_one] at hh
    nlinarith [Nat.sub_add_cancel hh]
  omega

theorem private_pairs (p : α → β) (T S : Finset α)
    (I : Finset ι) (D : ι → Finset α) (c m : ℕ)
    (hm : excess p S ≤ m)
    (hs : ∀ i ∈ I, D i ⊆ S) (hk : ∀ i ∈ I, (D i).card = c+1)
    (ht : ∀ i ∈ I, ∀ x ∈ D i, ∀ y ∈ D i, p x = p y)
    (hu : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ D i, ∀ y ∈ D i,
      x ≠ y → x ∈ D j → y ∈ D j → i = j)
    (hr : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → D i ∩ D j ⊆ T) :
    I.card*c*(c+1) ≤ T.card*(T.card-1)+2*(c+1)*m := by
  classical
  let U := I.biUnion D
  have he : c*U.card ≤ (c+1)*m := by
    apply le_trans (large_classes p U c ?_) (Nat.mul_le_mul_left _
      ((excess_mono _ (show U ⊆ S from biUnion_subset.mpr hs)).trans hm))
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact ⟨D i,subset_biUnion_of_mem _ hi,(hk i hi).ge,fun y hy => ht i hi y hy x hx⟩
  let B := fun i => D i \ T
  let A := fun i => D i ∩ T
  have hb : (I : Set ι).PairwiseDisjoint B := by
    intro i hi j hj hn
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (hr i hi j hj hn (mem_inter.mpr
      ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩))
  have ha : (I : Set ι).PairwiseDisjoint (fun i => (A i).offDiag) := by
    intro i hi j hj hn
    apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨h1,h2,hne⟩ := mem_offDiag.mp hx
    obtain ⟨h3,h4,_⟩ := mem_offDiag.mp hy
    exact hn (hu i hi j hj _ (mem_inter.mp h1).1 _ (mem_inter.mp h2).1 hne
      (mem_inter.mp h3).1 (mem_inter.mp h4).1)
  have hB := card_le_card (show I.biUnion B ⊆ U from biUnion_subset.mpr
    fun i hi => sdiff_subset.trans (subset_biUnion_of_mem D hi))
  rw [card_biUnion hb] at hB
  have hA := card_le_card (show I.biUnion (fun i => (A i).offDiag) ⊆ T.offDiag by
    apply biUnion_subset.mpr
    intro i _ z hz
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hz
    exact mem_offDiag.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2,hn⟩)
  rw [card_biUnion ha,offDiag_card,← Nat.mul_sub_one] at hA
  have hh (i) (hi : i ∈ I) : c*(c+1) ≤ (A i).offDiag.card + 2*c*(B i).card := by
    rw [offDiag_card,← Nat.mul_sub_one]
    apply private_loss
    rw [add_comm,show (B i).card + (A i).card = _ from card_sdiff_add_card_inter _ _,hk i hi]
  have hl := sum_le_sum hh
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,← mul_assoc] at hl
  apply hl.trans
  exact Nat.add_le_add hA ((Nat.mul_le_mul_left _ hB).trans (by
    rw [mul_assoc,mul_assoc];exact Nat.mul_le_mul_left _ he))

end Cascade
