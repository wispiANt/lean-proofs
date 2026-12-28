module

public import Joined.HiddenFieldCoordinates

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem hidden_part_feasible {n d : ℕ} (mode : HiddenFieldMode) (X : Row n)
    (hd : d ≤ n)
    (h : HiddenFieldMode.rec (motive := fun _ => Prop) (X.card ≤ d) (X.card+d ≤ n) mode) :
    (hiddenPartRows mode d X).Nonempty := by
  classical
  have hC : (Xᶜ : Row n).card = n-X.card := by rw [card_compl,Fintype.card_fin]
  cases mode with
  | contains =>
    change X.card ≤ d at h
    obtain ⟨Y,hY,hCard⟩ := exists_subset_card_eq (s := Xᶜ) (n := d-X.card) (by omega)
    have hD : Disjoint X Y := disjoint_compl_right.mono_right hY
    refine ⟨X ∪ Y,?_⟩
    simp only [hiddenPartRows,mem_filter,mem_powersetCard,slice,subset_univ,true_and]
    exact ⟨by rw [card_union_of_disjoint hD,hCard]; omega,subset_union_left⟩
  | avoids =>
    change X.card+d ≤ n at h
    obtain ⟨Y,hY,hCard⟩ := exists_subset_card_eq (s := Xᶜ) (n := d) (by omega)
    refine ⟨Y,?_⟩
    simp only [hiddenPartRows,mem_filter,mem_powersetCard,slice,subset_univ,true_and]
    exact ⟨hCard,disjoint_compl_right.mono_right hY⟩

/-- The hidden field has an actual nonempty conditioning population
whenever its part sizes fit in both coordinates. -/
theorem hidden_field_feasible {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) (X : Row a.n)
    (hI : F.insideSize ≤ b.m) (hO : F.outsideSize ≤ b.N)
    (hFitI : HiddenFieldMode.rec (motive := fun _ => Prop)
      (prefixCount b.m X ≤ F.insideSize) (prefixCount b.m X+F.insideSize ≤ b.m) F.mode)
    (hFitO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (X.card-prefixCount b.m X ≤ F.outsideSize)
      (X.card-prefixCount b.m X+F.outsideSize ≤ b.N) F.mode) :
    (F.conditionalRows b X).Nonempty := by
  let e := rankPairEquiv b hm
  let Y := e.symm X
  have hX : rankPairRow b hm Y = X := e.apply_symm_apply X
  have hInside : Y.1.card = prefixCount b.m X := by
    rw [← hX,prefixCount,rankPairRow_inside,card_map]
  have hOutside : Y.2.card = X.card-prefixCount b.m X := by
    rw [← hX]
    have H := card_sdiff_add_card_inter (rankPairRow b hm Y) (initialSegment a.n b.m)
    change (rankPairRow b hm Y \ initialSegment a.n b.m).card+
      prefixCount b.m (rankPairRow b hm Y) = (rankPairRow b hm Y).card at H
    rw [rankPairRow_outside,card_map] at H
    omega
  rw [← hInside] at hFitI
  rw [← hOutside] at hFitO
  obtain ⟨U,hU⟩ := hidden_part_feasible F.mode Y.1 hI hFitI
  obtain ⟨V,hV⟩ := hidden_part_feasible F.mode Y.2 hO hFitO
  refine ⟨rankPairRow b hm (U,V),?_⟩
  rw [← hX,hidden_field_conditioning_coordinates]
  exact mem_product.mpr ⟨hU,hV⟩

end WindowRanks
