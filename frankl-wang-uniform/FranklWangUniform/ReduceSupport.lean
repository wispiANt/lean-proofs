module

public import FranklWangUniform.AverageGain

@[expose] public section

namespace FranklWangUniform.Local
open Finset DrawSpace
noncomputable section
variable {n : ℕ} {p : EndpointParameters} {Q U A : Finset (Fin n)} {v : Fin n}
  {F : Family n}

theorem keep_trace (s : DrawSpace p Q) {d : Draw n} (hd : Valid p Q d)
    (hm : IncreasingOn (insert v Q) F) (ht : Stable p Q F v)
    (hu : U.card = p.q) (hq : insert v Q ⊆ U) (hv : v ∉ Q)
    (ha : A ⊆ U) (hc : A.card = p.l) :
    A ∩ Q ∈ update p Q F v d ↔ A ∩ insert v Q ∈ F := by
  have hle := card_le_card (inter_subset_left (s₁ := A) (s₂ := Q))
  rw [s.stable_mem hd hm ht inter_subset_right (by omega)]
  by_cases h : v ∈ A
  · have eq : A ∩ insert v Q = insert v (A ∩ Q) := by ext; simp; grind
    have hn : v ∉ A ∩ Q := fun e => hv (mem_inter.mp e).2
    have he := card_le_card (inter_subset_left (s₁ := A) (s₂ := insert v Q))
    rw [eq,card_insert_of_notMem hn] at he
    rw [eq,ite_eq_right (by omega : (A ∩ Q).card ≠ p.l)]
  have eq : A ∩ insert v Q = A ∩ Q := by ext; simp; grind
  rw [eq]
  split
  · rfl
  next hne =>
    refine ⟨fun he => ?_,fun he => hm _ he _ (insert_subset_insert _ inter_subset_right)
      (subset_insert _ _)⟩
    by_contra hn
    apply ht _ inter_subset_right ⟨hn,he⟩
    have e := card_union_add_card_inter A (insert v Q)
    have h' := card_le_card (union_subset ha hq)
    rw [eq,card_insert_of_notMem hv] at e
    unfold fractional
    omega

theorem initial_trans {W : Finset (Fin n)} (h : InitialIn W Q) (h' : InitialIn Q U) :
    InitialIn W U := by
  refine ⟨h.1.trans h'.1,?_⟩
  intro i hi j hj
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hj
  by_cases e : j ∈ Q
  · exact h.2 i hi j (mem_sdiff.mpr ⟨e,hn⟩)
  exact h'.2 i (h.1 hi) j (mem_sdiff.mpr ⟨hu,e⟩)

theorem reduce_to_five {Q : Finset (Fin n)} {F : Family n} (hd : p.l+1 < p.d) (hu : U.card = p.q)
    (hq : InitialIn Q U) (hl : 5 ≤ Q.card) (hf : F ⊆ Q.powerset)
    (hi : PairwiseIntersecting 1 F) (hm : IncreasingOn Q F) (hs : ShiftedIn Q F) :
    ∃ W G, InitialIn W U ∧ W.card = 5 ∧ G ⊆ W.powerset ∧ PairwiseIntersecting 1 G ∧
      IncreasingOn W G ∧ ShiftedIn W G ∧ score p Q.card F ≤ score p W.card G ∧
      (score p W.card G ≤ score p Q.card F →
       ∀ A ⊆ U, A.card = p.l → (A ∩ W ∈ G ↔ A ∩ Q ∈ F)) := by
  by_cases h : Q.card = 5
  · exact ⟨Q,F,hq,h,hf,hi,hm,hs,le_rfl,fun _ _ _ _ => Iff.rfl⟩
  have hne := card_pos.mp (by omega : 0 < Q.card)
  let v := Q.max' hne
  let R := Q.erase v
  have hv : v ∉ R := notMem_erase _ _
  have eq : insert v R = Q := insert_erase (max'_mem _ _)
  have ho : ∀ x ∈ R, x < v := fun x hx =>
    lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hx).2) (mem_erase.mp hx).1
  have hR : InitialIn R Q := by
    refine ⟨erase_subset _ _,?_⟩
    intro i hi j hj
    have hj' := mem_sdiff.mp hj
    have e : j = v := by_contra fun he => hj'.2 (mem_erase.mpr ⟨he,hj'.1⟩)
    exact e.symm ▸ ho i hi
  have hcard : Q.card = R.card+1 := eq ▸ card_insert_of_notMem hv
  have hu' := card_le_card hq.1
  have s : DrawSpace p R := ⟨by omega,by omega⟩
  have hm' : IncreasingOn (insert v R) F := eq.symm ▸ hm
  have hs' : ShiftedIn (insert v R) F := eq.symm ▸ hs
  obtain ⟨d,hd',hgain,hfix⟩ := s.best_draw hv (by rw [eq]; exact hf) hm' hd
  obtain ⟨hm₁,hi₁⟩ := s.update_ok hd' hv ho hs' hm' hi
  obtain ⟨H,hH,hi₂,hm₂,hs₂,hgain₂,hfix₂⟩ := reshift_score p (update_sub _ _ _ _ _) hi₁ hm₁
  obtain ⟨W,G,hw,hc,hg,hi₃,hm₃,hs₃,hgain₃,hfix₃⟩ :=
    reduce_to_five hd hu (initial_trans hR hq) s.lower hH hi₂ hm₂ hs₂
  rw [← hcard] at hgain hfix
  refine ⟨W,G,hw,hc,hg,hi₃,hm₃,hs₃,hgain.trans (hgain₂.trans hgain₃),?_⟩
  intro he A ha hc
  have ht := hfix (hgain₂.trans (hgain₃.trans he))
  have hle := (card_le_card (inter_subset_left (s₁ := A) (s₂ := R))).trans_eq hc
  rw [hfix₃ (he.trans (hgain.trans hgain₂)) A ha hc,
    hfix₂ _ (s.stable_fixed hd' hm' ht hv hs' hle) _ rfl,
    keep_trace s hd' hm' ht hu (by rw [eq]; exact hq.1) hv ha hc,eq]
termination_by Q.card
decreasing_by exact card_erase_lt_of_mem (max'_mem _ _)

end
end FranklWangUniform.Local
