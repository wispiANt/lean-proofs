module

public import FranklWangUniform.Exchanges

@[expose] public section

namespace FranklWangUniform
open Finset
variable {n r j : ℕ} {U X Y : Finset (Fin n)} {B : Family n}

def away (U : Finset (Fin n)) (B : Family n) (j : ℕ) :=
  (U.powersetCard j).filter fun Y => ∃ X ∈ B, Disjoint X Y

theorem disjoint_count (hx : X ∈ U.powersetCard r) (j : ℕ) :
    ((U.powersetCard j).filter (fun Y => Disjoint X Y)).card = (U.card-r).choose j := by
  obtain ⟨sx,cx⟩ := mem_powersetCard.mp hx
  have e : (U.powersetCard j).filter (fun Y => Disjoint X Y) = (U \ X).powersetCard j := by
    ext Y
    simp only [mem_filter,mem_powersetCard,disjoint_left]
    constructor
    · rintro ⟨⟨sy,cy⟩,hd⟩
      exact ⟨fun i hi => mem_sdiff.mpr ⟨sy hi,fun h => hd h hi⟩,cy⟩
    exact fun ⟨s,c⟩ => ⟨⟨s.trans sdiff_subset,c⟩,fun _ h h' => (mem_sdiff.mp (s h')).2 h⟩
  rw [e,card_powersetCard,card_sdiff_of_subset sx,cx]

theorem disjoint_sum (hb : B ⊆ U.powersetCard r) (j : ℕ) :
    (∑ Y ∈ U.powersetCard j, (B.filter (fun X => Disjoint Y X)).card) =
    B.card * (U.card-r).choose j := by
  simp only [card_filter]
  rw [sum_comm]
  have e (X) (hx : X ∈ B) :
      (∑ Y ∈ U.powersetCard j, if Disjoint Y X then 1 else 0 : ℕ) = (U.card-r).choose j := by
    simp_rw [disjoint_comm (b := X)]
    rw [← card_filter,disjoint_count (hb hx)]
  rw [sum_congr rfl e,sum_const,smul_eq_mul]

theorem away_density (hb : B ⊆ U.powersetCard r) (hne : B.Nonempty) (h : r+j < U.card) :
    B.card * U.card.choose j ≤ (away U B j).card * U.card.choose r ∧
    ((away U B j).card * U.card.choose r ≤ B.card * U.card.choose j →
      B = U.powersetCard r) := by
  let f (Y : Finset (Fin n)) := B.filter (fun X => Disjoint Y X)
  let g (Y : Finset (Fin n)) := (U.powersetCard r).filter (fun X => Disjoint Y X)
  have sub (Y) : f Y ⊆ g Y := filter_subset_filter _ hb
  have sums : (∑ Y ∈ away U B j, (f Y).card) = B.card * (U.card-r).choose j := by
    rw [← disjoint_sum hb j]
    apply sum_subset (filter_subset _ _)
    intro Y hy hn
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro X hx
    exact hn (mem_filter.mpr ⟨hy,X,(mem_filter.mp hx).1,(mem_filter.mp hx).2.symm⟩)
  have sums' : (∑ Y ∈ away U B j, (g Y).card) = (away U B j).card * (U.card-j).choose r := by
    unfold away g
    rw [sum_congr rfl (fun Y hy => disjoint_count (mem_filter.mp hy).1 r),sum_const,smul_eq_mul]
  have all := disjoint_sum (U := U) (r := r) (Subset.refl _) j
  rw [sum_congr rfl (fun Y hy => disjoint_count hy r),sum_const,smul_eq_mul,
    card_powersetCard,card_powersetCard] at all
  have e : (∑ Y ∈ away U B j, (f Y).card) ≤ (∑ Y ∈ away U B j, (g Y).card) :=
    sum_le_sum fun Y _ => card_le_card (sub Y)
  have eq : (∑ Y ∈ away U B j, (f Y).card) * U.card.choose r =
      B.card * U.card.choose j * (U.card-j).choose r := by
    rw [sums,mul_assoc,mul_comm ((U.card-r).choose j),← all,mul_assoc]
  have eq' : (∑ Y ∈ away U B j, (g Y).card) * U.card.choose r =
      (away U B j).card * U.card.choose r * (U.card-j).choose r := by rw [sums',mul_right_comm]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : r ≤ U.card-j))
    rw [← eq,← eq']
    exact Nat.mul_le_mul_right _ e
  intro he
  have le := Nat.mul_le_mul_right ((U.card-j).choose r) he
  rw [← eq,← eq'] at le
  have lt := Nat.le_of_mul_le_mul_right le (Nat.choose_pos (by omega : r ≤ U.card))
  have full (Y) (hy : Y ∈ away U B j) : f Y = g Y := by
    apply eq_of_subset_of_card_le (sub Y)
    by_contra! hn
    exact lt.not_gt (sum_lt_sum (fun X _ => card_le_card (sub X)) ⟨Y,hy,hn⟩)
  obtain ⟨X,hx⟩ := hne
  apply Subset.antisymm hb
  intro Z hz
  apply connected_layer (fun S => S ∈ B) (hb hx) hz hx
  intro C hc D hd hu hC
  obtain ⟨Y,sy,cy⟩ := exists_subset_card_eq (show j ≤ (U \ (C ∪ D)).card by
    rw [card_sdiff_of_subset (union_subset (mem_powersetCard.mp hc).1 (mem_powersetCard.mp hd).1)]
    omega)
  have hy : Y ∈ away U B j := mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨sy.trans sdiff_subset,cy⟩,C,hC,disjoint_left.mpr fun _ hc hy =>
      (mem_sdiff.mp (sy hy)).2 (mem_union_left _ hc)⟩
  have hy' : D ∈ g Y := mem_filter.mpr ⟨hd,disjoint_left.mpr fun _ hy hd =>
    (mem_sdiff.mp (sy hy)).2 (mem_union_right _ hd)⟩
  rw [← full Y hy] at hy'
  exact (mem_filter.mp hy').1

end FranklWangUniform
