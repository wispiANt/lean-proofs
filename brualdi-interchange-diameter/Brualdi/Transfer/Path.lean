module

public import Brualdi.Packing
public import Brualdi.Diameter

@[expose] public section

namespace BipartiteFeedback

open Finset

variable {r c : ℕ}

private theorem finish_switch_path (hr : 0 < r) (hc : 0 < c) (A B : Board r c)
    (h : SameMargins A B) :
    ∃ n, SwitchPath A B n ∧ 2*n ≤ (differences A B).card := by
  induction he : (differences A B).card using Nat.strong_induction_on generalizing A with
  | ind e ih =>
    by_cases hzero : e = 0
    · have hab : A = B := by
        funext i x
        by_contra hne
        have hm : (i,x) ∈ differences A B := mem_filter.mpr ⟨mem_univ _, hne⟩
        exact (card_pos.mpr ⟨_, hm⟩).ne' (he.trans hzero)
      subst A
      exact ⟨0, .refl _, by omega⟩
    obtain ⟨k, D, hk, _, hm, hdrop, hp⟩ := interchange_step hr hc A B h (by omega)
    obtain ⟨m, hq, hbound⟩ := ih (differences D B).card (by omega) D hm rfl
    exact ⟨_, hp.trans hq, by omega⟩

/-- A disjoint cycle keeps all of its original arcs after the indicated cells
are flipped, because their original orientations are recorded in E. -/
private theorem keep_disjoint_cycle (A B : Board r c)
    (E F : Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c))) (S : Finset (Fin r × Fin c))
    (hs : ∀ i x, (i,x) ∈ S →
      (if A i x then (Sum.inl i, Sum.inr x) else (Sum.inr x, Sum.inl i)) ∈ E)
    (hf : F ∈ cycleFamily (plus A B) (plus B A)) (hd : Disjoint E F) :
    F ∈ cycleFamily (plus (flipCells A S) B) (plus B (flipCells A S)) := by
  classical
  unfold cycleFamily at *
  obtain ⟨n,v,hn,hv,hi,he,hF⟩ := (mem_filter.mp hf).2
  refine mem_filter.mpr ⟨mem_univ _, n,v,hn,hv,hi,?_,hF⟩
  intro t ht
  have hm : (v t, v (t+1)) ∉ E := by
    intro hx
    apply Finset.disjoint_left.mp hd hx
    rw [hF]
    exact mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩
  have ha := he t ht
  revert hm ha
  cases v t <;> cases v (t+1) <;> intro hm ha
  · exact ha
  · rename_i i x
    have hbit := (mem_filter.mp ha).2.1
    have hout : (i,x) ∉ S := fun h => hm (by simpa [hbit] using hs i x h)
    simpa [Arc, plus, flipCells, hout] using ha
  · rename_i x i
    have hbit := (mem_filter.mp ha).2.2
    have hout : (i,x) ∉ S := fun h => hm (by simpa [hbit] using hs i x h)
    simpa [Arc, plus, flipCells, hout] using ha
  · exact ha

/-- Toggle a prescribed simple cycle while retaining every disjoint cycle. -/
private theorem packed_switch_step (A B : Board r c)
    (E : Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c)))
    (he : E ∈ cycleFamily (plus A B) (plus B A)) :
    ∃ (k : ℕ) (D : Board r c), 2 ≤ k ∧ SwitchPath A D (k-1) ∧
      (differences D B).card + 2*k = (differences A B).card ∧
      ∀ F ∈ cycleFamily (plus A B) (plus B A), Disjoint E F →
        F ∈ cycleFamily (plus D B) (plus B D) := by
  classical
  unfold cycleFamily at he
  obtain ⟨n,v,hn,hv,hi,harc,hE⟩ := (mem_filter.mp he).2
  let U (x : Fin c) := (plus A B x).filter fun i => (Sum.inl i, Sum.inr x) ∈ E
  let V (x : Fin c) := (plus B A x).filter fun i => (Sum.inr x, Sum.inl i) ∈ E
  have hd (x) : Disjoint (U x) (V x) := by
    apply Finset.disjoint_left.mpr
    intro i hp hn
    have h1 := (mem_filter.mp (mem_filter.mp hp).1).2.1
    have h2 := (mem_filter.mp (mem_filter.mp hn).1).2.2
    exact Bool.noConfusion (h1.symm.trans h2)
  have ha : ∀ t < n, Arc U V (v t) (v (t+1)) := by
    intro t ht
    have hm : (v t, v (t+1)) ∈ E := by
      rw [hE]
      exact mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩
    have ha := harc t ht
    revert hm ha
    cases v t <;> cases v (t+1) <;> intro hm ha
    · exact ha
    · exact mem_filter.mpr ⟨ha, hm⟩
    · exact mem_filter.mpr ⟨ha, hm⟩
    · exact ha
  obtain ⟨k,a,b,_,hk,hai,hbi,hclose,hedges⟩ := extract_cycle U V hd n v hn hv hi ha
  have hbits (t : ℕ) (ht : t < k) :
      a t ∈ plus A B (b t) ∧ a (t+1) ∈ plus B A (b t) :=
    ⟨(mem_filter.mp (hedges t ht).1).1, (mem_filter.mp (hedges t ht).2).1⟩
  have hab (t : ℕ) (ht : t < k) :
      A (a t) (b t) = true ∧ A (a (t+1)) (b t) = false :=
    ⟨(mem_filter.mp (hbits t ht).1).2.1, (mem_filter.mp (hbits t ht).2).2.2⟩
  refine ⟨k, _, hk, toggle_cycle A k a b hk hai hbi hclose hab,
    cycle_drop A B k a b hbi hbits, ?_⟩
  intro F hf hdis
  refine keep_disjoint_cycle A B E F _ ?_ hf hdis
  intro i x hs
  obtain ⟨t, ht, hm⟩ := mem_biUnion.mp hs
  have ht' := mem_range.mp ht
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [(hab t ht').1] using (mem_filter.mp (hedges t ht').1).2
  · simpa [(hab t ht').2] using (mem_filter.mp (hedges t ht').2).2

/-- A packing of signed difference cycles saves at least one switch per
cycle compared with half the number of disagreements. -/
theorem switch_from_packing (hr : 0 < r) (hc : 0 < c) (A B : Board r c)
    (h : SameMargins A B) (Z : Finset (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c))))
    (hz : Z ⊆ cycleFamily (plus A B) (plus B A))
    (hd : (Z : Set (Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c)))).Pairwise Disjoint) :
    ∃ n, SwitchPath A B n ∧ 2*(n + Z.card) ≤ (differences A B).card := by
  classical
  induction Z using Finset.induction_on generalizing A with
  | empty => simpa using finish_switch_path hr hc A B h
  | @insert E Z hE ih =>
    obtain ⟨k,D,hk,hp,hdrop,hkeep⟩ := packed_switch_step A B E (hz (mem_insert_self E Z))
    have hm : SameMargins D B :=
      ⟨fun i => (hp.margins.1 i).symm.trans (h.1 i),
       fun x => (hp.margins.2 x).symm.trans (h.2 x)⟩
    have hz' : Z ⊆ cycleFamily (plus D B) (plus B D) := by
      intro F hf
      exact hkeep F (hz (mem_insert_of_mem hf))
        (hd (mem_insert_self E Z) (mem_insert_of_mem hf) (fun h => hE (h.symm ▸ hf)))
    obtain ⟨m,hq,hbound⟩ := ih D hm hz' (hd.mono (fun _ hf => mem_insert_of_mem hf))
    rw [card_insert_of_notMem hE]
    exact ⟨_, hp.trans hq, by omega⟩

end BipartiteFeedback
