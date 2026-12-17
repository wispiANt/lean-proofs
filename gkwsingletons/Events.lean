module

public import Residual

@[expose] public section

open scoped Classical
noncomputable section
namespace GKWReflection
variable {V : Type*} [Fintype V]

theorem event_block (D : Set V → Prop) (w : Set V → ℝ) (A B : Set V)
    (f : Set (Set V) → ℝ) (hD : D B) (hne : B.Nonempty) (hA : B ⊆ A) :
    w B * (∑ Q ∈ (parts D (A \ B)).toFinset, f (insert B Q) * wt w Q) =
      ∑ P ∈ (parts D A).toFinset, if B ∈ P then f P * wt w P else 0 := by
  have hnot (Q : Set (Set V)) (hq : Q ∈ parts D (A \ B)) : B ∉ Q := by
    obtain ⟨x,hx⟩ := hne
    intro hb
    have h := Set.subset_sUnion_of_mem hb hx
    rw [hq.2.2] at h
    exact h.2 hx
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun Q _ => insert B Q) (fun P _ => P \ {B}) ?_ ?_ ?_ ?_ ?_
  · intro Q hq
    replace hq := Set.mem_toFinset.mp hq
    simp only [Finset.mem_filter, Set.mem_toFinset]
    refine ⟨⟨?_,?_,?_⟩, Set.mem_insert _ _⟩
    · rintro C (rfl|hc)
      · exact hD
      · exact hq.1 _ hc
    · rw [← Set.singleton_union, Set.pairwise_union_of_symm]
      refine ⟨Set.pairwise_singleton _ _, hq.2.1, ?_⟩
      rintro C (rfl : C = B) E he _
      apply Set.disjoint_left.mpr
      intro x hx hy
      have h := Set.subset_sUnion_of_mem he hy
      rw [hq.2.2] at h
      exact h.2 hx
    · rw [Set.sUnion_insert, hq.2.2, Set.union_sdiff_cancel hA]
  · intro P hp
    simp only [Finset.mem_filter, Set.mem_toFinset] at hp
    refine Set.mem_toFinset.mpr ⟨fun C hc => hp.1.1 _ hc.1,
      hp.1.2.1.mono Set.sdiff_subset, ?_⟩
    rw [← hp.1.2.2]
    ext x
    constructor
    · rintro ⟨C,⟨hc,hne'⟩,hx⟩
      exact ⟨⟨C,hc,hx⟩,Set.disjoint_left.mp (hp.1.2.1 hc hp.2 hne') hx⟩
    · rintro ⟨⟨C,hc,hx⟩,hn⟩
      exact ⟨C,⟨hc,fun h => hn ((show C = B from h) ▸ hx)⟩,hx⟩
  · intro Q hq
    have hn := hnot Q (Set.mem_toFinset.mp hq)
    ext C
    by_cases h : C = B <;> simp [h, hn]
  · intro P hp
    have hb := (Finset.mem_filter.mp hp).2
    ext C
    by_cases h : C = B <;> simp [h, hb]
  · intro Q hq
    have hn := hnot Q (Set.mem_toFinset.mp hq)
    simp only [wt, Set.toFinset_insert]
    rw [Finset.prod_insert (by simpa using hn)]
    ring


def avail (F D : Set V → Prop) (w : Set V → ℝ) (A : Set V) (i : V) :=
  ∑ P ∈ (parts F A).toFinset, if i ∈ matchingSet D P then wt w P else 0

theorem avail_through (F D : Set V → Prop) (w : Set V → ℝ) (A : Set V) (i : V) (hD : ∀ B, D B → F B) :
    avail F D w A i = ∑ B ∈ {B : Set V | D B ∧ i ∈ B ∧ B ⊆ A}.toFinset,
      w B * Z F w (A \ B) := by
  let S := {B : Set V | D B ∧ i ∈ B ∧ B ⊆ A}.toFinset
  calc
    _ = ∑ P ∈ (parts F A).toFinset, ∑ B ∈ S, if B ∈ P then wt w P else 0 := by
      refine Finset.sum_congr rfl fun P hp => ?_
      replace hp := Set.mem_toFinset.mp hp
      split_ifs with h
      · obtain ⟨C,hc,hD',hic⟩ := h
        have hs : C ∈ S := Set.mem_toFinset.mpr
          ⟨hD', hic, hp.2.2 ▸ Set.subset_sUnion_of_mem hc⟩
        rw [Finset.sum_eq_single_of_mem C hs, ite_eq_left hc]
        intro B hb hne
        exact ite_eq_right fun h => Set.disjoint_left.mp (hp.2.1 h hc hne)
          (Set.mem_toFinset.mp hb).2.1 hic
      · symm
        apply Finset.sum_eq_zero
        intro B hb
        exact ite_eq_right fun hB => h ⟨B,hB,(Set.mem_toFinset.mp hb).1,(Set.mem_toFinset.mp hb).2.1⟩
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B hb => ?_
      replace hb := Set.mem_toFinset.mp hb
      exact (Z_block F w A B (hD B hb.1) ⟨i,hb.2.1⟩ hb.2.2).symm

theorem avail_expand (F D : Set V → Prop) (w : Set V → ℝ) (t : ℝ) (N : V → Finset V)
    (hD : ∀ B, D B → F B) (hn : ∀ i, i ∉ N i)
    (hd : ∀ i B, i ∈ B → (D B ↔ B = {i} ∨ ∃ j ∈ N i, B = {i,j}))
    (hs : ∀ i, w {i} = t) (he : ∀ i, ∀ j ∈ N i, w {i,j} = 1)
    (A : Set V) (i : V) (hi : i ∈ A) :
    avail F D w A i = t * Z F w (A \ {i}) +
      ∑ k ∈ N i, if k ∈ A then Z F w ((A \ {i}) \ {k}) else 0 := by
  let S := {B : Set V | D B ∧ i ∈ B ∧ B ⊆ A}.toFinset
  have hsi : {i} ∈ S := Set.mem_toFinset.mpr
    ⟨(hd i {i} rfl).mpr (.inl rfl),rfl,Set.singleton_subset_iff.mpr hi⟩
  rw [avail_through F D w A i hD, ← Finset.add_sum_erase S _ hsi, hs, ← Finset.sum_filter]
  congr 1
  symm
  refine Finset.sum_bij (fun k _ => ({i,k} : Set V)) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hkn,hka⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_erase.mpr ⟨?_, Set.mem_toFinset.mpr
      ⟨(hd i _ (Set.mem_insert _ _)).mpr (.inr ⟨k,hkn,rfl⟩),
        Set.mem_insert _ _, Set.insert_subset hi (Set.singleton_subset_iff.mpr hka)⟩⟩
    intro h
    have hk' : k ∈ ({i} : Set V) := h ▸ (show k ∈ ({i,k} : Set V) by simp)
    exact hn i ((show k = i from hk') ▸ hkn)
  · intro k hk l _ h
    have hki : k ≠ i := fun e => hn i (e ▸ (Finset.mem_filter.mp hk).1)
    have hk' : k ∈ ({i,l} : Set V) := h ▸ (show k ∈ ({i,k} : Set V) by simp)
    simpa [hki] using hk'
  · intro B hb
    obtain ⟨hne,hb'⟩ := Finset.mem_erase.mp hb
    obtain ⟨hD,hBi,hBA⟩ := Set.mem_toFinset.mp hb'
    obtain ⟨j,hj,rfl⟩ := ((hd i B hBi).mp hD).resolve_left hne
    exact ⟨j, Finset.mem_filter.mpr ⟨hj,hBA (by simp)⟩,rfl⟩
  · intro k hk
    rw [he i k (Finset.mem_filter.mp hk).1, one_mul]
    congr 1
    ext
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

theorem mixed_expand (F D : Set V → Prop) (w : Set V → ℝ) (i j : V) (hne : i ≠ j)
    (hs : F {j}) :
    (∑ P ∈ (parts F Set.univ).toFinset,
      if i ∈ matchingSet D P ∧ {j} ∈ P then wt w P else 0) =
    w {j} * avail F D w (Set.univ \ {j}) i := by
  have H := event_block F w Set.univ {j}
    (fun P => if i ∈ matchingSet D P then 1 else 0) hs (Set.singleton_nonempty _) (Set.subset_univ _)
  have e (Q : Set (Set V)) : i ∈ matchingSet D (insert {j} Q) ↔ i ∈ matchingSet D Q := by
    constructor
    · rintro ⟨B,h,hb,hi⟩
      rcases Set.mem_insert_iff.mp h with rfl|hm
      · exact (hne hi).elim
      · exact ⟨B,hm,hb,hi⟩
    · rintro ⟨B,h,hb,hi⟩
      exact ⟨B,Set.mem_insert_of_mem _ h,hb,hi⟩
  simp only [e, ite_mul, one_mul, zero_mul] at H
  unfold avail
  rw [H]
  refine Finset.sum_congr rfl fun P _ => ?_
  split_ifs <;> simp_all

end GKWReflection
