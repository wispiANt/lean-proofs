module

public import GeneralPosition.Initial
public import GeneralPosition.Joint

@[expose] public section

open Finset Classical
namespace Cascade.Failure
noncomputable section
variable {d r k : ℕ} (f : Failure d r k) (J : Finset (Fin r))

theorem fixed_lists (h : ∑ i ∈ J, (f.rank i+1) ≤ transverse f.X f.x+1) :
    ∃ L, f.Lists J (f.ground J) L ∧ ∀ i ∈ J, Edge f.X f.x (L i) (f.support i) ∧
      L i ⊆ f.support i ∪ f.pool := by
  classical
  obtain ⟨A,ha,hd⟩ := f.anchors J h
  let e := Function.Embedding.subtype (· ∈ f.U)
  let L := fun i => if hi : i ∈ J then f.support i ∪ (A ⟨i,hi⟩).map e else ∅
  have hu (a : ↥J) : (A a).map e ⊆ f.pool := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := mem_map.mp hy
    change u.val ∈ f.pool
    simp [pool]
  have hh : f.Lists J (f.ground J) L := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i hi
      rw [show L i = _ from dite_eq_left hi]
      exact union_subset ((subset_biUnion_of_mem f.support hi).trans subset_union_right)
        ((hu _).trans subset_union_left)
    · intro i hi j hj hn
      change Disjoint (L i) (L j)
      simp only [L,dite_eq_left (show i ∈ J from hi),dite_eq_left (show j ∈ J from hj)]
      have hp (i) : Disjoint f.pool (f.support i) :=
        disjoint_left.mpr fun y hy h => f.pool_free hy i (by rw [← coe_support];exact h)
      refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr
        ⟨f.support_separate i hn,(hp i).symm.mono_right (hu _)⟩,
        disjoint_union_right.mpr ⟨(hp j).mono_left (hu _),?_⟩⟩
      apply disjoint_left.mpr
      intro y hy hy'
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
      obtain ⟨v,hv,he⟩ := mem_map.mp hy'
      exact disjoint_left.mp (hd (show (⟨i,hi⟩ : ↥J) ≠ ⟨j,hj⟩ from
        fun h => hn (congrArg Subtype.val h))) hu (e.injective he ▸ hv)
    intro i hi
    obtain ⟨E⟩ := (f.row i).change_exists ((hu ⟨i,hi⟩).trans (f.available_pool i))
      (f.input_of_circuit i (ha ⟨i,hi⟩))
    exact ⟨_,by rw [show L i = _ from dite_eq_left hi]; exact E.edge⟩
  refine ⟨L,hh,?_⟩
  intro i hi
  obtain ⟨E⟩ := (f.row i).change_exists ((hu ⟨i,hi⟩).trans (f.available_pool i))
    (f.input_of_circuit i (ha ⟨i,hi⟩))
  rw [show L i = _ from dite_eq_left hi]
  exact ⟨E.edge,union_subset subset_union_left ((hu _).trans subset_union_right)⟩

theorem retain (h : ∑ i ∈ J, (f.rank i+1) ≤ transverse f.X f.x+1)
    (D : Finset (Point d)) :
    ∃ I ⊆ J, J.card ≤ I.card+D.card ∧ ∃ L, f.Lists I (f.ground I \ D) L ∧
      ∀ i ∈ I, Edge f.X f.x (L i) (f.support i) := by
  obtain ⟨L,hl,he⟩ := f.fixed_lists J h
  let I := J.filter fun i => Disjoint (L i) D
  have hsub : I ⊆ J := filter_subset ..
  refine ⟨I,hsub,?_,L,⟨⟨?_,fun _ hi _ hj h => hl.sep (hsub hi) (hsub hj) h⟩,
    fun i hi => ⟨_,(he i (hsub hi)).1⟩⟩,fun i hi => (he i (hsub hi)).1⟩
  · let F := fun i => L i ∩ D
    have hsep : (↑(J \ I) : Set (Fin r)).PairwiseDisjoint F := fun _ hi _ hj h =>
      (hl.sep (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 h).mono inter_subset_left inter_subset_left
    have hle : (J \ I).biUnion F ⊆ D := biUnion_subset.mpr fun _ _ => inter_subset_right
    have hcard := card_le_card hle
    rw [card_biUnion hsep] at hcard
    have hpos : ∑ _ ∈ J \ I, 1 ≤ ∑ i ∈ J \ I, (F i).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hi
      apply card_pos.mpr
      exact not_disjoint_iff_nonempty_inter.mp fun hd => hn (mem_filter.mpr ⟨hj,hd⟩)
    rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset hsub] at hpos
    omega
  intro i hi y hy
  refine mem_sdiff.mpr ⟨?_,disjoint_left.mp (mem_filter.mp hi).2 hy⟩
  exact (union_subset (subset_biUnion_of_mem f.support hi |>.trans subset_union_right)
    subset_union_left) ((he i (hsub hi)).2 hy)

end
end Cascade.Failure
