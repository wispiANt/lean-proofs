module

public import GeneralPosition.Sparse
public import GeneralPosition.Tail

@[expose] public section

open Finset Classical
namespace Cascade.Failure
noncomputable section
variable {d r k : ℕ} (f : Failure d r k)
    (P : Finset (Fin r)) (D : Finset (Point d)) (i : Fin r)

-- Above rank six the high suppliers may rearrange their whole group.
def joint := (f.support i).filter fun y => ∃ B, Packing f.X f.x B ∧
    (∀ j, j ∈ P ∨ f.rank j < min 7 (f.rank i) → B j = f.A j) ∧
    (∀ u ∈ D, Free B u) ∧ Free B y

theorem joint_low (hi : f.rank i ≤ 6) : f.joint P D i = f.release P D i := by
  simp only [joint,release,Witness,min_eq_right (show f.rank i ≤ 7 by omega),and_assoc]
theorem joint_step (hi6 : f.rank i ≤ 6) (hi : i ∉ P) (hd : D ⊆ f.pool)
    {A : Finset (Point d)} (ha : A ⊆ f.pool \ D) (hc : Row.Input f.x (f.support i) A)
    (J : Finset (Fin r)) (hj : ∀ j ∈ J, i ≠ j ∧ f.rank i ≤ f.rank j) :
    let s := f.rank i
    let m := transverse f.X f.x
    let t := (f.release P D i).card
    s*((f.pool \ D).card + ∑ j ∈ J, (f.joint (insert i P) (D ∪ A) j).card) ≤
      min (t*(t-1)) ((m-s)*(m-s+1)) := by
  classical
  let Y := f.joint (insert i P) (D ∪ A)
  let L := (f.pool \ D) ∪ J.biUnion Y
  have hY (j) : Y j ⊆ f.support j := filter_subset _ _
  have hsep : (J : Set (Fin r)).PairwiseDisjoint Y :=
    fun j _ l _ h => (f.support_separate j h).mono (hY j) (hY l)
  have hdis : Disjoint (f.pool \ D) (J.biUnion Y) := by
    apply disjoint_left.mpr
    intro u hu h
    obtain ⟨j,_,hy⟩ := mem_biUnion.mp h
    apply f.pool_free (mem_sdiff.mp hu).1 j
    rw [← coe_support]; exact hY j hy
  have he : L.card = (f.pool \ D).card + ∑ j ∈ J, (Y j).card := by
    rw [card_union_of_disjoint hdis,card_biUnion hsep]
  have hl : L ⊆ f.X \ f.support i := by
    apply union_subset (sdiff_subset.trans (f.available_pool i))
    intro u hu
    obtain ⟨j,hj',hy⟩ := mem_biUnion.mp hu
    exact mem_sdiff.mpr ⟨(f.row j).sub (hY j hy),
      disjoint_right.mp (f.support_separate i (hj j hj').1) (hY j hy)⟩
  have hav (y) (hy : y ∈ L) : f.Available P D i (insert y A) := by
    rcases mem_union.mp hy with h|h
    · obtain ⟨W,hw,hwi,hf⟩ := f.original_available P D i hd
      exact ⟨W,hw,hwi,fun u hu => hf u (insert_subset h ha hu)⟩
    obtain ⟨j,hj',hy⟩ := mem_biUnion.mp h
    obtain ⟨hy,W,hw,hfix,hfree,hf⟩ := mem_filter.mp hy
    refine ⟨W,⟨hw,fun l h => hfix l ?_,fun u hu => hfree u (mem_union_left _ hu)⟩,
      hfix i (Or.inl (mem_insert_self ..)),?_⟩
    · exact h.imp (fun hl => mem_insert_of_mem hl) (fun hl => hl.trans_le (le_min (by omega) (hj j hj').2))
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨hf,fun h => f.pool_free (hd h) j (by rw [← coe_support]; exact hy)⟩
    exact ⟨hfree u (mem_union_right _ hu),(mem_sdiff.mp (ha hu)).2⟩
  have hh := (f.row i).group_bound (ha.trans subset_union_left) hl hc (f.release_sub P D i)
    (by
      intro y hy B hb hB
      obtain ⟨E⟩ := (f.row i).change_exists
        (hb.trans (insert_subset (hl hy) (ha.trans (sdiff_subset.trans (f.available_pool i))))) hB
      exact ⟨E,by simpa only [coe_support,rank] using f.release_change P D i hi (hav y hy) hb E⟩)
  dsimp only at hh
  rw [he] at hh
  simpa only [coe_support,rank,Y] using hh

end
end Cascade.Failure
