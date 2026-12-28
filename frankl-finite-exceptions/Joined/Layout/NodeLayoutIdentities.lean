module

public import Joined.Layout.NodeLayoutLeaf

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_layout_identities {q t : ℕ} {i : RowVertex} {U V : Finset RowVertex}
    {l r : RowVertex → RowVertex} (ha : NodeLayout q t i U V l r) (hi : i ∈ U) :
    Disjoint U V ∧
    (∀ f : RowVertex → ℝ, (∑ j ∈ U, (f (l j) + f (r j))) = ∑ j ∈ (U∪V).erase i, f j) ∧
    ∀ f : ℕ → ℝ, (∑ j ∈ V, ∑ x ∈ j.1, f x) = ∑ x ∈ i.1, f x := by
  obtain ⟨_,hv,_,_,_,hlinks,hs,_⟩ := ha
  have hd : Disjoint U V := by
    refine disjoint_left.mpr fun j hj hk => ?_
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hlinks j hj
    have h := (hv j hk).1
    rw [← h₂,card_union_of_disjoint h₁] at h
    omega
  refine ⟨hd,fun f => ?_,fun f => ?_⟩
  · suffices h : (∑ j ∈ U, (f (l j) + f (r j))) + f i = (∑ j ∈ (U∪V).erase i, f j) + f i from add_right_cancel h
    rw [hs,sum_erase_add _ _ (mem_union_left V hi),sum_union hd]
  · have h := hs (fun j => ∑ x ∈ j.1, f x)
    have he (j) (hj : j ∈ U) : (∑ x ∈ (l j).1, f x) + (∑ x ∈ (r j).1, f x) =
        ∑ x ∈ j.1, f x := by
      obtain ⟨h₁,h₂,_⟩ := hlinks j hj
      rw [← h₂,sum_union h₁]
    rw [sum_congr rfl he] at h
    exact (add_left_cancel h).symm

end Window.Pairs
