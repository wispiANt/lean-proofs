module

public import Mathlib.Algebra.BigOperators.Fin
public import Joined.Tree.DesignatedClippedGeometry

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

private theorem split_finite_set_sizes {n b : ℕ} (Q : Row n) (k : Fin b → ℕ)
    (hQ : Q.card = ∑ i, k i) :
    ∃ V : Fin b → Row n, univ.biUnion V = Q ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧ ∀ i, (V i).card = k i := by
  induction b generalizing Q with
  | zero =>
    have he : Q = ∅ := card_eq_zero.mp (by simpa using hQ)
    exact ⟨Fin.elim0,by simp [he],fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ b ih =>
    rw [Fin.sum_univ_succ] at hQ
    obtain ⟨L,hL,hk⟩ := exists_subset_card_eq (s := Q) (show k 0 ≤ Q.card by omega)
    have hcard : (Q \ L).card = ∑ i : Fin b, k i.succ := by rw [card_sdiff_of_subset hL,hQ]; omega
    obtain ⟨V,hV,hdV,hkV⟩ := ih (Q := Q \ L) (fun i => k i.succ) hcard
    have hsub (i : Fin b) : V i ⊆ Q \ L := by
      rw [← hV]
      exact subset_biUnion_of_mem _ (mem_univ i)
    have hdis (i : Fin b) : Disjoint L (V i) :=
      (disjoint_sdiff : Disjoint L (Q \ L)).mono_right (hsub i)
    let f : Fin (b+1) → Row n := Fin.cons L V
    refine ⟨f,?_,?_,?_⟩
    · have hu : univ.biUnion (Fin.cons L V) = L ∪ univ.biUnion V := by
        ext x
        simp only [mem_biUnion,mem_univ,true_and,mem_union,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ]
      rw [show f = Fin.cons L V from rfl,hu,hV]
      exact union_sdiff_of_subset hL
    · intro i
      refine Fin.cases (motive := fun i => ∀ ⦃j⦄, i ≠ j →
        Disjoint (f i) (f j)) ?_ ?_ i
      · intro j
        refine Fin.cases (motive := fun j => 0 ≠ j →
          Disjoint (f 0) (f j)) ?_ ?_ j
        · exact fun h => (h rfl).elim
        · exact fun j _ => by simpa [f] using hdis j
      · intro i j
        refine Fin.cases (motive := fun j => i.succ ≠ j →
          Disjoint (f i.succ) (f j)) ?_ ?_ j
        · exact fun _ => by simpa [f] using (hdis i).symm
        · intro j hij
          simpa [f] using hdV (fun he => hij (congrArg Fin.succ he))
    · intro i
      exact Fin.cases (motive := fun i => (f i).card = k i) (by simpa [f] using hk) (fun j => by simpa [f] using hkV j) i

/-- At the artificial bottom, every recipient keeps its prescribed
outside labels and receives exactly its remaining outside capacity. -/
theorem designated_clipped_partition_bottom {n b d low high outside : ℕ}
    (D : Family n) (I P Q : Row n) (marks : Fin b → Row n)
    (hP : P ⊆ I) (hQ : Disjoint Q I) (hMI : Disjoint (univ.biUnion marks) I)
    (hMQ : Disjoint (univ.biUnion marks) Q)
    (hM : Pairwise (fun i j => Disjoint (marks i) (marks j)))
    (hroom : ∀ i, (marks i).card ≤ outside) (hp : P.card = b*low)
    (hq : Q.card = b*outside-(univ.biUnion marks).card)
    (hd : low+outside = d) (hl : low ≤ high) :
    designatedClippedPartition D I d low high marks (P ∪ Q ∪ univ.biUnion marks) := by
  let T := univ.biUnion marks
  have hMc : T.card = ∑ i, (marks i).card := card_biUnion (fun i _ j _ hij => hM hij)
  have hbound (i : Fin b) : marks i ⊆ T := subset_biUnion_of_mem _ (mem_univ i)
  obtain ⟨X,hX,hXd,hXc⟩ := split_finite_set_sizes P (fun _ : Fin b => low) (by simpa using hp)
  obtain ⟨Y,hY,hYd,hYc⟩ := split_finite_set_sizes Q (fun i => outside-(marks i).card) (by
    rw [hq,hMc,Finset.sum_tsub_distrib univ (fun i _ => hroom i)]
    simp)
  have hXS (i : Fin b) : X i ⊆ I := subset_trans (show X i ⊆ P from by rw [← hX]; exact subset_biUnion_of_mem _ (mem_univ i)) hP
  have hYS (i : Fin b) : Y i ⊆ Q := by rw [← hY]; exact subset_biUnion_of_mem _ (mem_univ i)
  let V (i : Fin b) := Y i ∪ marks i
  have hVO (i : Fin b) : Disjoint (V i) I :=
    disjoint_union_left.mpr ⟨hQ.mono_left (hYS i),hMI.mono_left (hbound i)⟩
  have hVC (i : Fin b) : (V i).card = outside := by
    rw [card_union_of_disjoint (hMQ.symm.mono (hYS i) (hbound i)),hYc,Nat.sub_add_cancel (hroom i)]
  refine ⟨fun i => X i ∪ V i,?_,?_,?_⟩
  · rw [← hX,← hY]
    ext x
    simp only [V,mem_biUnion,mem_univ,true_and,mem_union]
    aesop
  · intro i j hij
    have hVV : Disjoint (V i) (V j) := disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hYd hij,hMQ.symm.mono (hYS i) (hbound j)⟩,
        disjoint_union_right.mpr ⟨hMQ.mono (hbound i) (hYS j),hM hij⟩⟩
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hXd hij,(hVO j).symm.mono_left (hXS i)⟩,
        disjoint_union_right.mpr ⟨(hVO i).mono_right (hXS j),hVV⟩⟩
  · intro i
    have hc : (X i ∪ V i).card = d := by
      rw [card_union_of_disjoint ((hVO i).symm.mono_left (hXS i)),hXc,hVC,hd]
    have hi : ((X i ∪ V i) ∩ I).card = low := by
      rw [union_inter_distrib_right,inter_eq_left.mpr (hXS i),
        disjoint_iff_inter_eq_empty.mp (hVO i),union_empty,hXc]
    exact ⟨subset_union_right.trans subset_union_right,hc,hi.symm.le,hi.le.trans hl,Or.inl hi⟩

end WindowTree
