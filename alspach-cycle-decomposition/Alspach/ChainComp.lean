module

public import Alspach.ChainClass

@[expose] public section

/-!
# Components of leave shapes (Asym 2.11-2.14)

* `oneComp_cyc`, `IsChainSeq.oneComp`, `IsRingSeq.oneComp`, `IsChain.oneComp`: a cycle, a chain and
  a ring each form exactly one non-trivial component (used in Asym 2.12: "If H is a 3-chain, then P
  satisfies the conditions of Lemma 2.11").
* `NComp L k`: "L has exactly k non-trivial components" (Asym 2.14): `L` is the union of `k` edge
  sets, each with one non-trivial component, pairwise sharing no vertex. `NComp.unique`: `k` is
  determined by `L`.
* `classify_one_deg4_ncomp` (Asym 2.14, proof, first sentence): with exactly `k` non-trivial
  components, `L` is a 2-chain plus `k - 1` vertex-disjoint cycles.
-/

namespace Alspach

open Finset

section Comp

variable {V : Type*} [DecidableEq V]

/-- Vertex separation: no vertex of an edge of `K` is on an edge of `M`. -/
def VSep (K M : Finset (Sym2 V)) : Prop := ∀ e ∈ K, ∀ f ∈ M, ∀ a ∈ e, a ∉ f

theorem vsep_not_mem {K M : Finset (Sym2 V)} (h : ∀ e ∈ K, ∀ f ∈ M, ∀ a ∈ e, a ∉ f)
    {e : Sym2 V} (hK : e ∈ K) : e ∉ M := by
  intro hM
  revert hK hM
  induction e using Sym2.ind with
  | h a b =>
    intro hK hM
    exact h _ hK _ hM a (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a b)

theorem OneComp.subset_or {P K M : Finset (Sym2 V)} (hc : OneComp P) (hcov : P ⊆ K ∪ M)
    (hsep : ∀ e ∈ K, ∀ f ∈ M, ∀ a ∈ e, a ∉ f) : P ⊆ K ∨ P ⊆ M := by
  have hu : P ∩ K ∪ P ∩ M = P := by
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.2 hcov
  rcases hc.2 (P ∩ K) (P ∩ M) hu
    (fun e he f hf => hsep e (Finset.mem_inter.1 he).2 f (Finset.mem_inter.1 hf).2) with h | h
  · right
    intro e he
    rcases Finset.mem_union.1 (hcov he) with h' | h'
    · have : e ∈ P ∩ K := Finset.mem_inter.2 ⟨he, h'⟩
      rw [h] at this
      simp at this
    · exact h'
  · left
    intro e he
    rcases Finset.mem_union.1 (hcov he) with h' | h'
    · exact h'
    · have : e ∈ P ∩ M := Finset.mem_inter.2 ⟨he, h'⟩
      rw [h] at this
      simp at this

/-- Two one-component edge sets with a common vertex form one component. -/
theorem oneComp_union {L₁ L₂ : Finset (Sym2 V)} (h1 : OneComp L₁) (h2 : OneComp L₂) {a : V}
    (ha1 : ∃ e ∈ L₁, a ∈ e) (ha2 : ∃ f ∈ L₂, a ∈ f) : OneComp (L₁ ∪ L₂) := by
  refine ⟨h1.1.mono Finset.subset_union_left, fun K M hKM hsep => ?_⟩
  have hc1 : L₁ ⊆ K ∪ M := by rw [hKM]; exact Finset.subset_union_left
  have hc2 : L₂ ⊆ K ∪ M := by rw [hKM]; exact Finset.subset_union_right
  obtain ⟨e, he, hae⟩ := ha1
  obtain ⟨f, hf, haf⟩ := ha2
  rcases h1.subset_or hc1 hsep with k1 | m1 <;> rcases h2.subset_or hc2 hsep with k2 | m2
  · right
    apply Finset.subset_empty.1
    intro g hg
    have : g ∈ L₁ ∪ L₂ := by rw [← hKM]; exact Finset.mem_union_right _ hg
    rcases Finset.mem_union.1 this with h | h
    · exact absurd hg (vsep_not_mem hsep (k1 h))
    · exact absurd hg (vsep_not_mem hsep (k2 h))
  · exact absurd haf (hsep e (k1 he) f (m2 hf) a hae)
  · exact absurd hae (hsep f (k2 hf) e (m1 he) a haf)
  · left
    apply Finset.subset_empty.1
    intro g hg
    have : g ∈ L₁ ∪ L₂ := by rw [← hKM]; exact Finset.mem_union_left _ hg
    rcases Finset.mem_union.1 this with h | h
    · exact absurd (m1 h) (vsep_not_mem hsep hg)
    · exact absurd (m2 h) (vsep_not_mem hsep hg)

/-- The edges of a path all lie on one side of a vertex separation. -/
theorem pe_one_side {K M : Finset (Sym2 V)} (hsep : ∀ e ∈ K, ∀ f ∈ M, ∀ a ∈ e, a ∉ f) :
    ∀ l : List V, (∀ e ∈ pe l, e ∈ K ∪ M) → (∀ e ∈ pe l, e ∈ K) ∨ (∀ e ∈ pe l, e ∈ M)
  | [] => fun _ => Or.inl (by simp)
  | [_] => fun _ => Or.inl (by simp)
  | a :: b :: t => fun h => by
    have hab := h s(a, b) (by simp)
    have hsub : ∀ e ∈ pe (b :: t), e ∈ K ∪ M := fun e he => h e (by
      rw [pe_cons_cons]
      exact List.mem_cons_of_mem _ he)
    rcases pe_one_side hsep (b :: t) hsub with ih | ih <;>
      rcases Finset.mem_union.1 hab with hK | hM
    · left
      intro e he
      rw [pe_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact hK
      · exact ih e he
    · cases t with
      | nil =>
        right
        intro e he
        simp only [pe_cons_cons, pe_single, List.mem_singleton] at he
        subst he
        exact hM
      | cons c t =>
        exact (hsep _ (ih s(b, c) (by simp)) _ hM b (Sym2.mem_mk_left b c)
          (Sym2.mem_mk_right a b)).elim
    · cases t with
      | nil =>
        left
        intro e he
        simp only [pe_cons_cons, pe_single, List.mem_singleton] at he
        subst he
        exact hK
      | cons c t =>
        exact (hsep _ hK _ (ih s(b, c) (by simp)) b (Sym2.mem_mk_right a b)
          (Sym2.mem_mk_left b c)).elim
    · right
      intro e he
      rw [pe_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact hM
      · exact ih e he

/-- A cycle is one non-trivial component. -/
theorem oneComp_cyc {l : List V} (hl : IsCycleList l) : OneComp (cyc l) := by
  refine ⟨cyc_nonempty hl, fun K M hKM hsep => ?_⟩
  obtain ⟨a, t, rfl⟩ : ∃ a t, l = a :: t := by
    cases l with
    | nil =>
      have := (isCycleList_iff.1 hl).2
      simp at this
    | cons a t => exact ⟨a, t, rfl⟩
  have hmem : ∀ e, e ∈ cyc (a :: t) ↔ e ∈ pe (a :: (t ++ [a])) := fun e => by
    rw [mem_cyc, cycleEdges_cons]
  have hcov : ∀ e ∈ pe (a :: (t ++ [a])), e ∈ K ∪ M := fun e he => by
    rw [hKM, hmem]
    exact he
  rcases pe_one_side hsep _ hcov with h | h
  · right
    apply Finset.subset_empty.1
    intro f hf
    have : f ∈ cyc (a :: t) := by rw [← hKM]; exact Finset.mem_union_right _ hf
    exact absurd hf (vsep_not_mem hsep (h f ((hmem f).1 this)))
  · left
    apply Finset.subset_empty.1
    intro f hf
    have : f ∈ cyc (a :: t) := by rw [← hKM]; exact Finset.mem_union_left _ hf
    exact absurd (h f ((hmem f).1 this)) (vsep_not_mem hsep hf)

theorem exists_edge_of_mem {c : List V} (hc : IsCycleList c) {a : V} (ha : a ∈ c) :
    ∃ e ∈ cyc c, a ∈ e :=
  deg_pos_iff.1 (by rw [deg_cyc hc, if_pos ha]; norm_num)

/-- Cycles in which consecutive ones share a vertex form one component. -/
theorem oneComp_cycs : ∀ (A : List (List V)), A ≠ [] → (∀ c ∈ A, IsCycleList c) →
    (∀ i (h : i + 1 < A.length), ∃ a, a ∈ A[i] ∧ a ∈ A[i + 1]) → OneComp (cycs A)
  | [], h, _, _ => absurd rfl h
  | [c], _, hc, _ => by
    rw [cycs_cons, cycs_nil, Finset.union_empty]
    exact oneComp_cyc (hc c (by simp))
  | c :: d :: A, _, hc, hm => by
    rw [cycs_cons]
    have ih := oneComp_cycs (d :: A) (by simp) (fun e he => hc e (List.mem_cons_of_mem _ he))
      (fun i hi => by
        obtain ⟨a, h1, h2⟩ := hm (i + 1) (by simp at hi ⊢; omega)
        exact ⟨a, by simpa using h1, by simpa using h2⟩)
    obtain ⟨a, h1, h2⟩ := hm 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
    have hcc := hc c (by simp)
    have hdc := hc d (by simp)
    obtain ⟨e, he, hae⟩ := exists_edge_of_mem hcc h1
    obtain ⟨f, hf, haf⟩ := exists_edge_of_mem hdc h2
    exact oneComp_union (oneComp_cyc hcc) ih ⟨e, he, hae⟩
      ⟨f, cyc_subset_cycs (by simp) hf, haf⟩

theorem IsChainSeq.oneComp {A : List (List V)} {x : List V} (hA : IsChainSeq A x) :
    OneComp (cycs A) := by
  have h2 := hA.two_le
  refine oneComp_cycs A (fun h => by simp [h] at h2) hA.isCycle fun i hi => ?_
  have hlx := hA.length_x
  exact ⟨x[i]'(by omega), (hA.meet i hi _).2 rfl⟩

theorem IsRingSeq.oneComp {A : List (List V)} {x : List V} (hA : IsRingSeq A x) :
    OneComp (cycs A) := by
  have h3 := hA.three_le
  refine oneComp_cycs A (fun h => by simp [h] at h3) hA.isCycle fun i hi => ?_
  have hlx := hA.length_x
  exact ⟨x[i + 1]'(by omega), (hA.meet i hi _).2 rfl⟩

/-- A chain is one non-trivial component. -/
theorem IsChain.oneComp {L : Finset (Sym2 V)} {as : List ℕ} (h : IsChain L as) : OneComp L := by
  obtain ⟨A, x, hA, -, rfl⟩ := h
  exact hA.oneComp

/-- A ring is one non-trivial component. -/
theorem IsRing.oneComp {L : Finset (Sym2 V)} {as : List ℕ} (h : IsRing L as) : OneComp L := by
  obtain ⟨A, x, hA, -, rfl⟩ := h
  exact hA.oneComp

/-! ## Number of non-trivial components -/

/-- Asym 2.14: "`L` has exactly `k` non-trivial components". -/
def NComp (L : Finset (Sym2 V)) (k : ℕ) : Prop :=
  ∃ Ps : List (Finset (Sym2 V)), Ps.length = k ∧ (∀ P ∈ Ps, OneComp P) ∧ Ps.Pairwise VSep ∧
    L = Ps.foldr (· ∪ ·) ∅

theorem mem_foldr_union {Ps : List (Finset (Sym2 V))} {e : Sym2 V} :
    e ∈ Ps.foldr (· ∪ ·) ∅ ↔ ∃ P ∈ Ps, e ∈ P := by
  induction Ps with
  | nil => simp
  | cons P Ps ih =>
    simp [ih]

theorem vsep_of_pairwise {Ps : List (Finset (Sym2 V))} (h : Ps.Pairwise VSep) {P Q : Finset (Sym2 V)}
    (hP : P ∈ Ps) (hQ : Q ∈ Ps) (hPQ : P ≠ Q) : VSep P Q := by
  rcases pairwise_or h hP hQ hPQ with h1 | h1
  · exact h1
  · exact fun e he f hf a hae haf => h1 f hf e he a haf hae

/-- A one-component part of `L` meeting a part `Q` of a component partition of `L` lies in `Q`. -/
theorem subset_part {L P Q : Finset (Sym2 V)} {Qs : List (Finset (Sym2 V))} (hP : OneComp P)
    (hPL : P ⊆ L) (hQs : Qs.Pairwise VSep) (hL : L = Qs.foldr (· ∪ ·) ∅) (hQ : Q ∈ Qs)
    {e : Sym2 V} (heP : e ∈ P) (heQ : e ∈ Q) : P ⊆ Q := by
  have hsep : ∀ g ∈ Q, ∀ f ∈ L \ Q, ∀ a ∈ g, a ∉ f := by
    intro g hg f hf a hag haf
    obtain ⟨hfL, hfQ⟩ := Finset.mem_sdiff.1 hf
    rw [hL, mem_foldr_union] at hfL
    obtain ⟨Q', hQ', hfQ'⟩ := hfL
    have hne : Q ≠ Q' := by
      rintro rfl
      exact hfQ hfQ'
    exact vsep_of_pairwise hQs hQ hQ' hne g hg f hfQ' a hag haf
  rcases hP.subset_or (fun g hg => by
      by_cases h : g ∈ Q
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hPL hg, h⟩)) hsep with h | h
  · exact h
  · exact absurd heQ (Finset.mem_sdiff.1 (h heP)).2

theorem nodup_of_parts {Ps : List (Finset (Sym2 V))} (h1 : ∀ P ∈ Ps, OneComp P)
    (h2 : Ps.Pairwise VSep) : Ps.Nodup := by
  refine h2.imp_of_mem fun {P Q} hP _ hPQ heq => ?_
  subst heq
  obtain ⟨e, he⟩ := (h1 P hP).1
  exact vsep_not_mem hPQ he he

/-- The number of non-trivial components is well defined. -/
theorem NComp.unique {L : Finset (Sym2 V)} {k k' : ℕ} (h : NComp L k) (h' : NComp L k') :
    k = k' := by
  obtain ⟨Ps, rfl, hP1, hP2, hPL⟩ := h
  obtain ⟨Qs, rfl, hQ1, hQ2, hQL⟩ := h'
  have key : ∀ (As Bs : List (Finset (Sym2 V))), (∀ P ∈ As, OneComp P) → As.Pairwise VSep →
      L = As.foldr (· ∪ ·) ∅ → (∀ P ∈ Bs, OneComp P) → Bs.Pairwise VSep →
      L = Bs.foldr (· ∪ ·) ∅ → ∀ P ∈ As, P ∈ Bs := by
    intro As Bs hA1 hA2 hAL hB1 hB2 hBL P hP
    obtain ⟨e, he⟩ := (hA1 P hP).1
    have hPL : P ⊆ L := fun g hg => by
      rw [hAL, mem_foldr_union]
      exact ⟨P, hP, hg⟩
    have heL : e ∈ L := hPL he
    rw [hBL, mem_foldr_union] at heL
    obtain ⟨Q, hQ, heQ⟩ := heL
    have hQL : Q ⊆ L := fun g hg => by
      rw [hBL, mem_foldr_union]
      exact ⟨Q, hQ, hg⟩
    have h1 := subset_part (hA1 P hP) hPL hB2 hBL hQ he heQ
    have h2 := subset_part (hB1 Q hQ) hQL hA2 hAL hP heQ he
    rw [Finset.Subset.antisymm h1 h2]
    exact hQ
  have hPQ := key Ps Qs hP1 hP2 hPL hQ1 hQ2 hQL
  have hQP := key Qs Ps hQ1 hQ2 hQL hP1 hP2 hPL
  rw [← card_toFinset_of_nodup (nodup_of_parts hP1 hP2),
    ← card_toFinset_of_nodup (nodup_of_parts hQ1 hQ2)]
  congr 1
  ext P
  simp only [List.mem_toFinset]
  exact ⟨hPQ P, hQP P⟩

theorem foldr_map_cyc (B : List (List V)) : (B.map cyc).foldr (· ∪ ·) ∅ = cycs B := by
  induction B with
  | nil => rfl
  | cons c B ih => simp only [List.map_cons, List.foldr_cons, ih, cycs_cons]

theorem mem_of_mem_cycs_chain2 {x y : List V} {w : V} {e : Sym2 V}
    (he : e ∈ cycs (chain2 x w y)) {a : V} (ha : a ∈ e) : a ∈ x ++ w :: y := by
  rw [cycs_chain2, Finset.mem_union, mem_cyc, mem_cyc] at he
  rcases he with he | he
  · have := mem_of_mem_cycleEdges he ha
    rw [List.mem_append, List.mem_singleton] at this
    rcases this with h | h
    · exact List.mem_append_left _ h
    · rw [h]
      exact List.mem_append_right _ (List.mem_cons_self ..)
  · exact List.mem_append_right _ (mem_of_mem_cycleEdges he ha)

/-- Asym 2.14, proof, first sentence (p. 1266): exactly one vertex `w` of degree 4, all others of
degree 0 or 2, and exactly `k` non-trivial components: `L` is a 2-chain `(x.., w) · (w, y..)`
plus `k - 1` vertex-disjoint cycles `B` avoiding it. -/
theorem classify_one_deg4_ncomp [Fintype V] {L : Finset (Sym2 V)} (hL : NoLoop L) {w : V}
    (hw : deg L w = 4) (h02 : ∀ v, v ≠ w → deg L v = 0 ∨ deg L v = 2) {k : ℕ} (hk : NComp L k) :
    ∃ (x y : List V) (B : List (List V)), (x ++ w :: y).Nodup ∧
      IsChainSeq (chain2 x w y) [w] ∧ (∀ c ∈ B, IsCycleList c) ∧ VDisj B ∧
      (∀ c ∈ B, ∀ a ∈ c, a ∉ x ++ w :: y) ∧ L = cycs (chain2 x w y) ∪ cycs B ∧
      B.length + 1 = k := by
  obtain ⟨x, y, B, hnd, hch, hB, hvd, hoff, hLe⟩ := classify_one_deg4 hL hw h02
  refine ⟨x, y, B, hnd, hch, hB, hvd, hoff, hLe, NComp.unique ?_ hk⟩
  refine ⟨cycs (chain2 x w y) :: B.map cyc, by simp, ?_, ?_, ?_⟩
  · intro P hP
    rcases List.mem_cons.1 hP with rfl | hP
    · exact hch.oneComp
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hP
      exact oneComp_cyc (hB c hc)
  · refine List.pairwise_cons.2 ⟨?_, ?_⟩
    · intro P hP e he f hf a hae haf
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hP
      exact hoff c hc a (mem_of_mem_cycleEdges (mem_cyc.1 hf) haf)
        (mem_of_mem_cycs_chain2 he hae)
    · refine List.pairwise_map.2 (List.Pairwise.imp ?_ hvd)
      intro c d hcd e he f hf a hae haf
      exact hcd a (mem_of_mem_cycleEdges (mem_cyc.1 he) hae)
        (mem_of_mem_cycleEdges (mem_cyc.1 hf) haf)
  · simp only [List.foldr_cons]
    rw [foldr_map_cyc, hLe]

end Comp

end Alspach
