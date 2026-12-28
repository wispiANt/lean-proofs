module

public import Joined.NodeLayoutRegions

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_layout_join {q t w : ℕ} {i a b : RowVertex} {U V X Y : Finset RowVertex}
    {l r d e : RowVertex → RowVertex} (ha : NodeLayout q t a U V l r)
    (hb : NodeLayout q w b X Y d e) (hi : NodeLinks q i a b)
    (ho : ∀ x ∈ a.1, ∀ y ∈ b.1, x < y) :
    ∃ L R : RowVertex → RowVertex,
      NodeLayout q (t+w) i (insert i (U ∪ X)) (V ∪ Y) L R := by
  obtain ⟨hd,hv,hout,hs,ht,hn⟩ := node_layout_regions ha hb hi
  let L j := if j = i then a else if j ∈ U then l j else d j
  let R j := if j = i then b else if j ∈ U then r j else e j
  have hroot : L i = a ∧ R i = b := by simp [L,R]
  have hu (j) (hj : j ∈ U) : L j = l j ∧ R j = r j := by
    have hne : j ≠ i := by rintro rfl;exact hout (mem_union_left _ hj)
    simp [L,R,hne,hj]
  have hx (j) (hj : j ∈ X) : L j = d j ∧ R j = e j := by
    have hne : j ≠ i := by rintro rfl;exact hout (mem_union_right _ hj)
    simp [L,R,hne,disjoint_right.mp hd hj]
  have hc : i.1.card = a.1.card+b.1.card := by rw [← hi.2.1,card_union_of_disjoint hi.1]
  refine ⟨L,R,?_,ht,?_,?_,hn,?_,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact ⟨by rw [hc];have := hi.2.2.1;omega,Subset.rfl⟩
    exact ⟨(hs j h).1,(hs j h).2.1⟩
  · rw [card_union_of_disjoint hv,hc]
    exact Nat.add_le_add ha.2.2.1 hb.2.2.1
  · rw [filter_union,card_union_of_disjoint (hv.mono (filter_subset _ _) (filter_subset _ _)),
      ha.2.2.2.1,hb.2.2.2.1]
  · intro j hj
    rcases mem_insert.mp hj with rfl|h
    · rw [hroot.1,hroot.2];exact hi
    rcases mem_union.mp h with h|h
    · rw [(hu j h).1,(hu j h).2];exact ha.2.2.2.2.2.1 j h
    · rw [(hx j h).1,(hx j h).2];exact hb.2.2.2.2.2.1 j h
  · intro f
    rw [sum_insert hout,sum_insert hout,sum_union hd,sum_union hd,sum_union hv,hroot.1,hroot.2]
    have h₁ : (∑ j ∈ U, (f (L j)+f (R j))) = ∑ j ∈ U, (f (l j)+f (r j)) :=
      sum_congr rfl fun j hj => by rw [(hu j hj).1,(hu j hj).2]
    have h₂ : (∑ j ∈ X, (f (L j)+f (R j))) = ∑ j ∈ X, (f (d j)+f (e j)) :=
      sum_congr rfl fun j hj => by rw [(hx j hj).1,(hx j hj).2]
    rw [h₁,h₂]
    linarith [ha.2.2.2.2.2.2.1 f,hb.2.2.2.2.2.2.1 f]
  · intro j hj x hx y hy z hz hxz hzy
    rw [← hi.2.1] at hz
    rcases mem_union.mp hj with hj|hj
    · have hz' : z ∈ a.1 := (mem_union.mp hz).resolve_right fun h =>
        absurd (ho y ((ha.2.1 j hj).2 hy) z h) (by omega)
      exact ha.2.2.2.2.2.2.2 j hj x hx y hy z hz' hxz hzy
    · have hz' : z ∈ b.1 := (mem_union.mp hz).resolve_left fun h =>
        absurd (ho z h x ((hb.2.1 j hj).2 hx)) (by omega)
      exact hb.2.2.2.2.2.2.2 j hj x hx y hy z hz' hxz hzy

end Window.Pairs
