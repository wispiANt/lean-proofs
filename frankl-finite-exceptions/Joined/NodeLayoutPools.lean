module

public import Joined.NodeLayoutSide
public import Joined.NodeSlotImage

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_layout_pools {q t g N n a b s : ℕ} {root : RowVertex} {U V : Finset RowVertex}
    {l r : RowVertex → RowVertex} (ha : NodeLayout q t root U V l r) (hi : root ∈ U)
    (label : Fin s ↪ Fin N) (hgl : 4*(s/(l root).1.card+1) ≤ g)
    (hgr : 4*(s/(r root).1.card+1) ≤ g)
    (ψ : Fin N ↪ Fin n) (ρ : Equiv.Perm (Fin N)) (σ : Fin a ↪ Fin n) (τ : Fin b ↪ Fin n)
    (I : Row n) (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map ψ) I)
    (ht : univ.map τ = (ρ • (univ.map label)ᶜ).map ψ) :
    let Q := nodeRecipients label (l root).1 (r root).1
    let F (i : RowVertex) := (ρ • Q i.1).map ψ
    F (l root) = (ρ • univ.map label).map ψ ∧ F (r root) = (ρ • univ.map label).map ψ ∧
    (∀ i, Disjoint (univ.map τ ∪ F i) I ∧ Disjoint (univ.map σ ∪ univ.map τ) (F i)) ∧
    ∀ i ∈ U.erase root, F i = F (l i) ∪ F (r i) ∧ Disjoint (F (l i)) (F (r i)) ∧
      4*(F (l i)).card ≤ (l i).1.card*g ∧ 4*(F (r i)).card ≤ (r i).1.card*g := by
  intro Q F
  obtain ⟨hd,_,hl,hr,_⟩ := ha.2.2.2.2.2.1 root hi
  have hp : 0 < (l root).1.card := by omega
  have hp' : 0 < (r root).1.card := by omega
  obtain ⟨h₁,h₂,hsub,_⟩ := node_recipients label _ _ hd hp hp'
  refine ⟨by unfold F Q;rw [h₁],by unfold F Q;rw [h₂],?_,?_⟩
  · intro i
    have hF : Disjoint (F i) I := hout.mono_left (map_subset_map.mpr (subset_univ _))
    rw [ht,disjoint_union_left,disjoint_union_left]
    exact ⟨⟨hout.mono_left (map_subset_map.mpr (subset_univ _)),hF⟩,
      hF.symm.mono_left hin,(node_slot_image ψ ρ _ _).2.2.1
        (disjoint_compl_left.mono_right (hsub i.1))⟩
  · intro i hi'
    obtain ⟨hne,hmem⟩ := mem_erase.mp hi'
    have hs := node_layout_side ha hi i (mem_union_left _ hmem) hne
    obtain ⟨hd',he,_⟩ := ha.2.2.2.2.2.1 i hmem
    have alloc := node_allocation label _ _ hd hp hp' hgl hgr
    obtain ⟨hu,hdis⟩ := (alloc i.1 hs).2.1 _ _ hd' he
    have hcard (j : RowVertex) (hj : j.1 ⊆ i.1) : 4*(F j).card ≤ j.1.card*g := by
      unfold F
      rw [card_map,card_smul_finset]
      exact (alloc j.1 (hs.imp (Subset.trans hj) (Subset.trans hj))).1
    have hm := node_slot_image ψ ρ (Q (l i).1) (Q (r i).1)
    refine ⟨?_,hm.2.2.1 hdis,hcard _ (by rw [← he];exact subset_union_left),
      hcard _ (by rw [← he];exact subset_union_right)⟩
    unfold F
    rw [show Q i.1 = _ from hu]
    exact hm.2.1

end Window.Pairs
