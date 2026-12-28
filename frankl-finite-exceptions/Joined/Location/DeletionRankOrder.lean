module

public import Mathlib.Data.Finset.Sort
public import Joined.Window.Basic

@[expose] public section

namespace Window.Location

open Finset

theorem count_before_order_index {n d : ℕ} (X : Row n) (hX : X.card = d) (i : Fin d) :
    prefixCount (X.orderEmbOfFin hX i).val X = i.val := by
  let R := X.orderEmbOfFin hX
  have hMap : (initialSegment d i.val).map R.toEmbedding =
      X ∩ initialSegment n (R i).val := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨orderEmbOfFin_mem _ _ _, mem_initialSegment.mpr
        (R.strictMono (mem_initialSegment.mp hj))⟩
    · intro hx
      obtain ⟨hx,hx'⟩ := mem_inter.mp hx
      have hj : x ∈ (univ : Row d).map R.toEmbedding := by
        simpa [R,map_orderEmbOfFin_univ] using hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp hj
      exact mem_map.mpr ⟨j,mem_initialSegment.mpr (R.lt_iff_lt.mp (mem_initialSegment.mp hx')),rfl⟩
  unfold prefixCount
  change (X ∩ initialSegment n (R i).val).card = _
  rw [← hMap,card_map,card_initialSegment i.isLt.le]

theorem complement_prefix_count {n : ℕ} (X : Row n) {t : ℕ} (ht : t ≤ n) :
    prefixCount t X + prefixCount t Xᶜ = t := by
  let A := initialSegment n t
  have hC : Xᶜ ∩ A = A \ (X ∩ A) := by
    ext z
    simp only [mem_inter,mem_sdiff,mem_compl]
    tauto
  change (X ∩ A).card + (Xᶜ ∩ A).card = t
  rw [hC,card_sdiff_of_subset inter_subset_right, show A.card = t from card_initialSegment ht]
  have hh := card_le_card (inter_subset_right (s₁ := X) (s₂ := A))
  change _ ≤ (initialSegment n t).card at hh
  rw [card_initialSegment ht] at hh
  omega

/-- A fixed zero ordinal lies before a fixed one ordinal precisely when
the position of that one exceeds the sum of the two ordinals. -/
theorem zero_before_one_iff {n d : ℕ} (X : Row n) (hX : X.card = d)
    (i : Fin d) (j : Fin (n-d)) :
    ((Xᶜ).orderEmbOfFin (by rw [card_compl,Fintype.card_fin,hX]) j).val <
      (X.orderEmbOfFin hX i).val ↔ i.val+j.val < (X.orderEmbOfFin hX i).val := by
  let R := X.orderEmbOfFin hX
  let Z := (Xᶜ).orderEmbOfFin (by rw [card_compl,Fintype.card_fin,hX])
  have hI := count_before_order_index X hX i
  have hJ := complement_prefix_count X (R i).isLt.le
  have hC : (initialSegment (n-d) (prefixCount (R i).val Xᶜ)).map Z.toEmbedding =
      Xᶜ ∩ initialSegment n (R i).val := by
    -- The order is seen directly by counting each ordered zero before the cut.
    let A := (univ : Row (n-d)).filter fun t => (Z t).val < (R i).val
    have hA : A.map Z.toEmbedding = Xᶜ ∩ initialSegment n (R i).val := by
      ext z
      constructor
      · intro hz
        obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
        exact mem_inter.mpr ⟨orderEmbOfFin_mem _ _ _,mem_initialSegment.mpr (mem_filter.mp ha).2⟩
      · intro hz
        have hz' : z ∈ (univ : Row (n-d)).map Z.toEmbedding := by
          rw [show (univ : Row (n-d)).map Z.toEmbedding = Xᶜ from map_orderEmbOfFin_univ _ _]
          exact (mem_inter.mp hz).1
        obtain ⟨a,_,rfl⟩ := mem_map.mp hz'
        exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,mem_initialSegment.mp (mem_inter.mp hz).2⟩,rfl⟩
    have hN : A.card = prefixCount (R i).val Xᶜ := by rw [← card_map Z.toEmbedding,hA]; rfl
    have hEq : initialSegment (n-d) A.card = A := by
      apply eq_of_subset_of_card_le
      · intro t ht
        by_contra! hn
        have hUpper : A ⊆ initialSegment (n-d) t.val := by
          intro z hz
          by_contra! zz
          have h₀ : t ≤ z := by simpa [mem_initialSegment,not_lt] using zz
          exact hn (mem_filter.mpr ⟨mem_univ _, (Z.monotone h₀).trans_lt (mem_filter.mp hz).2⟩)
        have hHa := card_le_card hUpper
        rw [card_initialSegment t.isLt.le] at hHa
        have ht' := mem_initialSegment.mp ht
        omega
      · rw [card_initialSegment (by simpa using card_le_univ A)]
    rw [← hN,hEq,hA]
  have hmem : (Z j).val < (R i).val ↔ j.val < prefixCount (R i).val Xᶜ := by
    constructor
    · intro hj
      have hm : Z j ∈ Xᶜ ∩ initialSegment n (R i).val :=
        mem_inter.mpr ⟨orderEmbOfFin_mem _ _ _,mem_initialSegment.mpr hj⟩
      rw [← hC] at hm
      obtain ⟨u,hu,hEq⟩ := mem_map.mp hm
      have he := Z.injective hEq
      simpa [he,mem_initialSegment] using hu
    · intro hj
      have hm : Z j ∈ (initialSegment (n-d) (prefixCount (R i).val Xᶜ)).map Z.toEmbedding :=
        mem_map.mpr ⟨j,mem_initialSegment.mpr hj,rfl⟩
      rw [hC] at hm
      exact mem_initialSegment.mp (mem_inter.mp hm).2
  change _ ↔ i.val+j.val < (R i).val
  rw [hmem]
  change prefixCount (R i).val X = _ at hI
  omega

end Window.Location
