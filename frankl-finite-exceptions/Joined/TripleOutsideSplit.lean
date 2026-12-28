module

public import Joined.TrialReadPartition

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_outside_split {β : Type*} [DecidableEq β] (S U V : Finset β)
    (h : Disjoint U V) (hs : U ∪ V ⊆ S) (u v : ℤ)
    (hu : U.card ≤ u) (hv : V.card ≤ v) (hc : (S.card:ℤ) = u+v) :
    ∃ X Y : Finset β, Disjoint X Y ∧ X ∪ Y = S ∧ U ⊆ X ∧ V ⊆ Y ∧
      (X.card:ℤ) = u ∧ (Y.card:ℤ) = v := by
  have hv' := (union_subset_iff.mp hs).2
  have hu' : U ⊆ S \ V := by
    intro x hx
    exact mem_sdiff.mpr ⟨(union_subset_iff.mp hs).1 hx,disjoint_left.mp h hx⟩
  obtain ⟨X,hux,hx,he⟩ := exists_subsuperset_card_eq (n := u.toNat) hu'
    (by omega) (by rw [card_sdiff_of_subset hv']; omega)
  have hx' := hx.trans sdiff_subset
  refine ⟨X,S \ X,disjoint_sdiff_self_right,union_sdiff_of_subset hx',hux,?_,by omega,?_⟩
  · intro x hvx
    exact mem_sdiff.mpr ⟨hv' hvx,fun hxx => (mem_sdiff.mp (hx hxx)).2 hvx⟩
  · rw [card_sdiff_of_subset hx']
    have := card_le_card hx'
    omega

end Window.Pairs
