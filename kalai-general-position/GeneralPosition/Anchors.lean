module

public import GeneralPosition.Palette

@[expose] public section

namespace Cascade.Failure
variable {d r k : ℕ} (f : Failure d r k)

def Blocker (b : Fin r) (R : Finset ↥f.U) : Prop :=
  ∀ A, Circuit (f.vectors f.data b) A → ∃ v ∈ A, v ∈ R

theorem blockers (I : Finset (Fin r))
    (hi : ∑ i ∈ I, rowRank (f.A i) ≤ transverse f.X f.x)
    (R : Fin r → Finset ↥f.U) (hb : ∀ i ∈ I, f.Blocker i (R i))
    (hr : ∀ i ∈ I, (R i).card + rowRank (f.A i) ≤ transverse f.X f.x)
    (t : ↥f.U) :
    ∃ v : ↥I ↪ ↥f.U, ∀ i, v i ∈ R i.val ∧ v i ≠ t := by
  classical
  let _ := f.finite.fintype
  obtain ⟨owner,ht,ho⟩ := f.palette I hi t
  have hex (i : ↥I) : ∃ u, u ∉ R i.val ∧ f.Serves owner t u i.val := by
    by_cases h : t ∈ R i.val
    · obtain ⟨T,ht',hs,hT⟩ := ho {i.val} (Finset.singleton_subset_iff.mpr i.property)
      simp only [Finset.sum_singleton] at hs
      have hn : ¬ T ⊆ R i.val := by
        intro hsub
        have hh := Finset.card_le_card (Finset.insert_subset h hsub)
        rw [Finset.card_insert_of_notMem ht'] at hh
        have := hr i.val i.property
        omega
      obtain ⟨u,hu,hout⟩ := Finset.not_subset.mp hn
      exact ⟨u,hout,(hT u hu).2 _ (Finset.mem_singleton_self _)⟩
    exact ⟨t,h,ht _ i.property⟩
  have hrep (i : ↥I) : ∃ v ∈ R i.val, v ≠ t ∧ owner v = i.val := by
    obtain ⟨u,hu,A,_,hc,ha⟩ := hex i
    obtain ⟨v,hv,hR⟩ := hb _ i.property _ hc
    exact ⟨v,hR,ha v ((Finset.mem_insert.mp hv).resolve_left (fun h => hu (h ▸ hR)))⟩
  choose v hv ht' he using hrep
  exact ⟨⟨v,fun i j h => Subtype.ext ((he i).symm.trans
    ((congrArg owner h).trans (he j)))⟩,fun i => ⟨hv i,ht' i⟩⟩

theorem anchors (I : Finset (Fin r))
    (hi : ∑ i ∈ I, (rowRank (f.A i) + 1) ≤ transverse f.X f.x + 1) :
    ∃ A : ↥I → Finset ↥f.U, (∀ i, Circuit (f.vectors f.data i.val) (A i)) ∧
      Pairwise (Function.onFun Disjoint A) := by
  classical
  let _ := f.finite.fintype
  by_cases hn : I.Nonempty
  case neg =>
    have : IsEmpty ↥I := ⟨fun i => hn ⟨i,i.property⟩⟩
    exact ⟨fun _ => ∅,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at hi
  have hpos := Finset.card_pos.mpr hn
  obtain ⟨x,hx⟩ := f.unused_nonempty
  let t : ↥f.U := ⟨x,hx⟩
  obtain ⟨owner,ht,ho⟩ := f.palette I (by omega) t
  obtain ⟨T,hT,hs,he⟩ := ho I (Finset.Subset.refl _)
  let D := insert t T
  have hd : Fintype.card ↥I ≤ Fintype.card ↥D := by
    rw [Fintype.card_coe,Fintype.card_coe,Finset.card_insert_of_notMem hT]
    omega
  let u := (Function.Embedding.nonempty_of_card_le hd).some
  have hv (i : ↥I) : f.Serves owner t (u i).val i.val := by
    rcases Finset.mem_insert.mp (u i).property with h|h
    · rw [h]; exact ht _ i.property
    exact (he _ h).2 _ i.property
  unfold Serves at hv
  choose A ha hc ho' using hv
  have hnot (i j : ↥I) : (u i).val ∉ A j := by
    intro h
    obtain ⟨hne,heq⟩ := ho' j _ h
    exact (he _ ((Finset.mem_insert.mp (u i).property).resolve_left hne)).1
      (heq.symm ▸ j.property)
  refine ⟨fun i => insert (u i).val (A i),hc,fun i j hij => Finset.disjoint_left.mpr ?_⟩
  intro v hi hj
  rcases Finset.mem_insert.mp hi with rfl|hi <;> rcases Finset.mem_insert.mp hj with h|h
  · exact hij (u.injective (Subtype.ext h))
  · exact hnot i j h
  · exact hnot j i (h ▸ hi)
  exact hij (Subtype.ext ((ho' i _ hi).2.symm.trans (ho' j _ h).2))

end Cascade.Failure
