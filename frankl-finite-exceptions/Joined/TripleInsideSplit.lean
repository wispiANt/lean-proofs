module

public import Joined.TrialReadPartition

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_inside_split {α : Type*} [DecidableEq α] (R X Y : Finset α)
    (h : Disjoint X Y) (hs : R ⊆ X ∪ Y) (a b l i j z : ℤ)
    (ha : 0 ≤ a+l) (hb : 0 ≤ b+l) (hi : l ≤ i) (hj : l ≤ j)
    (hx : (X.card:ℤ) = a+i) (hy : (Y.card:ℤ) = b+j)
    (hc : (R.card:ℤ) = a+b+z) (hz : l+l ≤ z) :
    ∃ u v : ℤ, l ≤ u ∧ u ≤ i ∧ l ≤ v ∧ v ≤ j ∧ u+v = z ∧
      ∃ U V : Finset α, Disjoint U V ∧ U ∪ V = R ∧
        (U.card:ℤ) = a+u ∧ (V.card:ℤ) = b+v ∧ (u = l ∨ U ⊆ X) ∧ (v = l ∨ V ⊆ Y) := by
  let A := R ∩ X
  let B := R ∩ Y
  have hA : A ⊆ R := inter_subset_left
  have hB : B ⊆ R := inter_subset_left
  have hX : A ⊆ X := inter_subset_right
  have hY : B ⊆ Y := inter_subset_right
  have hab := h.mono hX hY
  have he : A ∪ B = R := by unfold A B; rw [← inter_union_distrib_left,inter_eq_left.mpr hs]
  have hn := card_union_of_disjoint hab
  rw [he] at hn
  have ha' := card_le_card hX
  have hb' := card_le_card hY
  by_cases hu : (A.card:ℤ) < a+l
  · obtain ⟨V,hv,hv'⟩ := exists_subset_card_eq (s := B) (n := (b+(z-l)).toNat) (by omega)
    have hvr := hv.trans hB
    refine ⟨l,z-l,by omega,by omega,by omega,by omega,by omega,R \ V,V,
      disjoint_sdiff_self_left,sdiff_union_of_subset hvr,?_,by omega,Or.inl rfl,Or.inr (hv.trans hY)⟩
    rw [card_sdiff_of_subset hvr]
    omega
  by_cases hv : (B.card:ℤ) < b+l
  · obtain ⟨U,hu,hu'⟩ := exists_subset_card_eq (s := A) (n := (a+(z-l)).toNat) (by omega)
    have hur := hu.trans hA
    refine ⟨z-l,l,by omega,by omega,by omega,by omega,by omega,U,R \ U,
      disjoint_sdiff_self_right,union_sdiff_of_subset hur,by omega,?_,Or.inr (hu.trans hX),Or.inl rfl⟩
    rw [card_sdiff_of_subset hur]
    omega
  exact ⟨A.card-a,B.card-b,by omega,by omega,by omega,by omega,by omega,A,B,hab,he,
    by omega,by omega,Or.inr hX,Or.inr hY⟩

end Window.Pairs
