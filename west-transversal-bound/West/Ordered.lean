module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

/- Adapted from Google DeepMind's MainTheorem.lean (Apache License, Version 2.0).
The ordered-edge argument is isolated from the minimal-counterexample construction. -/

public import Papers.arxiv_2606_16921.Coverability
public import Papers.arxiv_2606_16921.MinimalCounterexample

public section

namespace Papers.arxiv_2606_16921

open scoped Finset _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

private lemma exists_edge_containing_pair_of_shadow {V : Type*} {H : Hypergraph V}
    {p : Sym2 V} (hp : p ∈ (shadowGraph H).edgeSet) :
    ∃ e ∈ E(H), ∀ v ∈ p, v ∈ e := by
  induction p using Sym2.ind with
  | _ u w =>
    obtain ⟨_, e, heE, _, hu, hw⟩ := (shadowGraph_adj_iff (H := H)).mp hp
    refine ⟨e, heE, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hu
    · exact hw

/-- A sequence of admissible additions reaching a factor-critical graph gives a saving. -/
theorem saving_of_subsequence {V : Type*} [Fintype V] {H : Hypergraph V}
    (hcard : 1 < Nat.card V) (x : V) (t : ℕ) (G : Fin t → SimpleGraph V)
    (ht1 : 1 ≤ t) (hG0 : G ⟨0, by omega⟩ ≤ initialShadowGraph H x)
    (hthree : threeShadow H ⊆ (G ⟨0, by omega⟩).edgeSet)
    (hGfc : (G ⟨t - 1, by omega⟩).IsFactorCritical)
    (hGstep : ∀ (k : ℕ) (hk : k + 1 < t),
        let Gk := G ⟨k, Nat.lt_of_succ_lt hk⟩
        let Gk1 := G ⟨k + 1, hk⟩
        ((Gk.gallaiEdmondsA Finset.univ).card + 1 = (Gk.gallaiEdmondsComps Finset.univ).card ∧
          1 ≤ (Gk.gallaiEdmondsA Finset.univ).card) ∧
        ∃ u w : V,
          {u, w} ∈ E(H) ∧ ¬ Gk.Adj u w ∧
          Gk1 = Gk ⊔ SimpleGraph.fromEdgeSet {s(u, w)} ∧
          ∃ K ∈ Gk.gallaiEdmondsComps Finset.univ,
            3 ≤ K.card ∧ x ∉ K ∧ ((u ∈ K ∧ w ∉ K) ∨ (w ∈ K ∧ u ∉ K))) :
    edgeCoverNum H ≤ (Nat.card V - 1) / 2 := by
  classical
  have hcard1 : 1 < Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
  -- Monotonicity of the sequence `G` and containment in `shadowGraph H`
  have hG_succ : ∀ (k : ℕ) (hk : k + 1 < t),
      G ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ G ⟨k + 1, hk⟩ := by
    intro k hk
    obtain ⟨_, u, w, _, _, heq, _⟩ := hGstep k hk
    rw [heq]
    exact le_sup_left
  have hG_mono : ∀ {a b : ℕ} (ha : a < t) (hb : b < t), a ≤ b → G ⟨a, ha⟩ ≤ G ⟨b, hb⟩ := by
    intro a b ha hb hab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact le_rfl
    | succ b ih =>
      by_cases hab' : a = b + 1
      · subst hab'; exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hG_succ b hb)
  have hG_le_shadow : ∀ (k : ℕ) (hk : k < t), G ⟨k, hk⟩ ≤ shadowGraph H := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact hG0.trans (initialShadowGraph_le_shadowGraph H x)
    | succ k ih =>
      intro hk
      obtain ⟨_, u, w, heuw, _, heq, K, _, _, _, hcross⟩ := hGstep k hk
      rw [heq]
      refine sup_le (ih (Nat.lt_of_succ_lt hk)) fun a b hab ↦ ?_
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hab
      have heab : {a, b} ∈ E(H) := by
        rcases Sym2.eq_iff.mp hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact heuw
        · rwa [Set.pair_comm]
      exact (shadowGraph_adj_iff (H := H)).mpr
        ⟨hab.2, {a, b}, heab, Or.inl (Set.ncard_pair hab.2),
          Set.mem_insert a {b}, Set.mem_insert_of_mem a (Set.mem_singleton b)⟩
  let Gtop : SimpleGraph V := G ⟨t - 1, by omega⟩
  -- Birth stage of each edge in `Gtop`
  have hex_stage : ∀ p : Gtop.edgeSet, ∃ k : ℕ, ∃ hk : k < t, p.1 ∈ (G ⟨k, hk⟩).edgeSet :=
    fun p ↦ ⟨t - 1, by omega, p.2⟩
  let stage : Gtop.edgeSet → ℕ := fun p ↦ Nat.find (hex_stage p)
  have hstage_spec : ∀ p : Gtop.edgeSet,
      ∃ hk : stage p < t, p.1 ∈ (G ⟨stage p, hk⟩).edgeSet :=
    fun p ↦ Nat.find_spec (hex_stage p)
  have hstage_lt : ∀ p : Gtop.edgeSet, stage p < t := fun p ↦ (hstage_spec p).1
  have hstage_mem : ∀ p : Gtop.edgeSet, p.1 ∈ (G ⟨stage p, hstage_lt p⟩).edgeSet :=
    fun p ↦ (hstage_spec p).2
  have hstage_le_iff : ∀ (p : Gtop.edgeSet) {k : ℕ} (hk : k < t),
      p.1 ∈ (G ⟨k, hk⟩).edgeSet ↔ stage p ≤ k := by
    intro p k hk
    constructor
    · intro hmem
      exact Nat.find_min' (hex_stage p) ⟨hk, hmem⟩
    · intro hle
      exact SimpleGraph.edgeSet_mono (hG_mono (hstage_lt p) hk hle) (hstage_mem p)
  have hstage_succ_eq : ∀ (p : Gtop.edgeSet) {k : ℕ} (hk : k + 1 < t),
      stage p = k + 1 →
      ∀ {u w : V}, G ⟨k + 1, hk⟩ = G ⟨k, Nat.lt_of_succ_lt hk⟩ ⊔ SimpleGraph.fromEdgeSet {s(u, w)} →
        p.1 = s(u, w) := by
    intro p k hk hst u w heq
    have hmem1 : p.1 ∈ (G ⟨k + 1, hk⟩).edgeSet :=
      (hstage_le_iff p hk).mpr (by omega)
    have hnot0 : p.1 ∉ (G ⟨k, Nat.lt_of_succ_lt hk⟩).edgeSet := by
      intro hmem0
      have hle := (hstage_le_iff p (Nat.lt_of_succ_lt hk)).mp hmem0
      omega
    obtain ⟨p_val, hp_top⟩ := p
    induction p_val using Sym2.ind with
    | _ a b =>
      change (G ⟨k + 1, hk⟩).Adj a b at hmem1
      change ¬ (G ⟨k, Nat.lt_of_succ_lt hk⟩).Adj a b at hnot0
      rw [heq] at hmem1
      rcases hmem1 with hadj0 | hadj1
      · exact (hnot0 hadj0).elim
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hadj1
        exact hadj1.1
  -- Linear edge order `lt` putting `E^{(1)}` first and then `e_1, ..., e_{t-1}` in order
  let eFin : Gtop.edgeSet ≃ Fin (Fintype.card Gtop.edgeSet) := Fintype.equivFin Gtop.edgeSet
  let lt : Gtop.edgeSet → Gtop.edgeSet → Prop := fun p q ↦
    stage p < stage q ∨ (stage p = stage q ∧ (eFin p).1 < (eFin q).1)
  let : IsStrictTotalOrder Gtop.edgeSet lt :=
    { irrefl := fun p h ↦ by
        rcases h with hlt | ⟨_, hlt⟩ <;> omega
      trans := fun a b c h1 h2 ↦ by
        rcases h1 with h1 | ⟨h1e, h1i⟩ <;> rcases h2 with h2 | ⟨h2e, h2i⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr ⟨h1e.trans h2e, by omega⟩
      trichotomous := fun a b h1 h2 ↦ by
        by_cases hs1 : stage a < stage b
        · exact (h1 (Or.inl hs1)).elim
        · by_cases hs2 : stage b < stage a
          · exact (h2 (Or.inl hs2)).elim
          · have hseq : stage a = stage b := by omega
            by_cases hi1 : (eFin a).1 < (eFin b).1
            · exact (h1 (Or.inr ⟨hseq, hi1⟩)).elim
            · by_cases hi2 : (eFin b).1 < (eFin a).1
              · exact (h2 (Or.inr ⟨hseq.symm, hi2⟩)).elim
              · exact eFin.injective (Fin.ext (by omega)) }
  have hprec_eq : ∀ (p : Gtop.edgeSet) {k : ℕ} (hk : k + 1 < t),
      stage p = k + 1 → precedingSubgraph Gtop lt p = G ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    intro p k hk hst
    obtain ⟨_, u, w, _, _, heq, _⟩ := hGstep k hk
    have hp_eq : p.1 = s(u, w) := hstage_succ_eq p hk hst heq
    ext a b
    rw [precedingSubgraph_adj_iff]
    constructor
    · rintro ⟨hpq, hlt⟩
      let q : Gtop.edgeSet := ⟨s(a, b), hpq⟩
      have hlt' : stage q < stage p ∨ (stage q = stage p ∧ (eFin q).1 < (eFin p).1) := hlt
      have hsq : stage q ≤ k := by
        rcases hlt' with hs | ⟨hseq, hi⟩
        · omega
        · have hq_eq : q.1 = s(u, w) := hstage_succ_eq q hk (hseq.trans hst) heq
          have hqp : q = p := Subtype.ext (hq_eq.trans hp_eq.symm)
          rw [hqp] at hi
          omega
      exact (hstage_le_iff q (Nat.lt_of_succ_lt hk)).mpr hsq
    · intro hab
      have htop : Gtop.Adj a b := hG_mono (Nat.lt_of_succ_lt hk) (by omega) (by omega) hab
      refine ⟨htop, Or.inl ?_⟩
      have hle := (hstage_le_iff ⟨s(a, b), htop⟩ (Nat.lt_of_succ_lt hk)).mp hab
      omega
  -- The `3`-uniform hypergraph `H₃ = (V, E_3)`
  let H₃ : Hypergraph V :=
    { vertexSet := Set.univ
      edgeSet := {e ∈ E(H) | e.ncard = 3}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hH₃_unif : H₃.IsUniform 3 := fun e he ↦ ⟨Set.toFinite e, he.2⟩
  have hH₃_shad : threeShadow H₃ = threeShadow H := by
    ext p
    induction p using Sym2.ind with
    | _ a b =>
      simp only [mk_mem_threeShadow_iff]
      constructor
      · rintro ⟨hne, e, ⟨heH, hcard3⟩, _, ha, hb⟩
        exact ⟨hne, e, heH, hcard3, ha, hb⟩
      · rintro ⟨hne, e, heH, hcard3, ha, hb⟩
        exact ⟨hne, e, ⟨heH, hcard3⟩, hcard3, ha, hb⟩
  have hH₃_two : ∀ e ∈ E(H₃), ContainsTwoEdgesOf Gtop e := by
    intro e ⟨heH, hcard3⟩
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Set.ncard_eq_three.mp hcard3
    have hmem_ab : s(a, b) ∈ threeShadow H :=
      mk_mem_threeShadow_iff.mpr ⟨hab, {a, b, d}, heH, hcard3, by simp, by simp⟩
    have hmem_ad : s(a, d) ∈ threeShadow H :=
      mk_mem_threeShadow_iff.mpr ⟨had, {a, b, d}, heH, hcard3, by simp, by simp⟩
    have hadj_ab : Gtop.Adj a b := hG_mono (by omega) (by omega) (Nat.zero_le _)
      (hthree hmem_ab)
    have hadj_ad : Gtop.Adj a d := hG_mono (by omega) (by omega) (Nat.zero_le _)
      (hthree hmem_ad)
    exact ContainsTwoEdgesOf.of_adj_three hadj_ab hadj_ad hbd
  -- Every edge of `Gtop` satisfies `(α)`, `(β)`, or `(γ)`
  have hcond : ∀ p : Gtop.edgeSet, EdgeOrderCondition Gtop lt H₃ x p := by
    intro p
    rw [edgeOrderCondition_iff]
    cases hst : stage p with
    | zero =>
      have hmem0 : p.1 ∈ (initialShadowGraph H x).edgeSet := by
        have h1 := hstage_mem p
        apply SimpleGraph.edgeSet_mono hG0
        simpa only [hst] using h1
      obtain ⟨p_val, hp_top⟩ := p
      induction p_val using Sym2.ind with
      | _ a b =>
        obtain ⟨_, ⟨_, hor⟩ | h3⟩ := (initialShadowGraph_adj_iff (H := H) (x := x)).mp hmem0
        · refine Or.inl ?_
          rcases hor with rfl | rfl
          · exact Sym2.mem_mk_left a b
          · exact Sym2.mem_mk_right a b
        · exact Or.inr (Or.inl (hH₃_shad.symm ▸ h3))
    | succ k =>
      have hk : k + 1 < t := hst ▸ hstage_lt p
      obtain ⟨⟨hA_eq, hA_pos⟩, u, w, _, _, heq, K, hK, hK3, hxNotK, hcross⟩ := hGstep k hk
      have hp_eq : p.1 = s(u, w) := hstage_succ_eq p hk hst heq
      have hpre : precedingSubgraph Gtop lt p = G ⟨k, Nat.lt_of_succ_lt hk⟩ :=
        hprec_eq p hk hst
      refine Or.inr (Or.inr ?_)
      rw [hpre]
      refine ⟨hA_eq, hA_pos, K, hK, hK3, hxNotK, ?_⟩
      rcases hcross with ⟨huK, hwNotK⟩ | ⟨hwK, huNotK⟩
      · exact ⟨u, w, hp_eq, huK, hwNotK⟩
      · exact ⟨w, u, hp_eq.trans Sym2.eq_swap, hwK, huNotK⟩
  -- Apply Lemma 3.10 to obtain a `Gtop!H₃` cover of `Set.univ`
  obtain ⟨e₃, M, hcov⟩ := exists_ghCoverable_of_edgeOrder hcard1 lt hGfc hH₃_unif hH₃_two x hcond
  have hcard_M : M.card + 1 = (Nat.card V - 1) / 2 := by
    have h1 := (IsGHCover.card_eq hcov).2
    rwa [Set.ncard_univ] at h1
  -- Replace each edge of `M ⊆ E(Gtop) ⊆ E(shadowGraph H)` by a containing edge of `H`
  have hM_shadow : ∀ p ∈ M, ∃ e ∈ E(H), ∀ v ∈ p, v ∈ e := fun p hp ↦
    exists_edge_containing_pair_of_shadow
      (SimpleGraph.edgeSet_mono (hG_le_shadow (t - 1) (by omega)) (hcov.2.2.1 p hp))
  let edgeOf : Sym2 V → Set V := fun p ↦
    if hp : p ∈ M then (hM_shadow p hp).choose else e₃
  let C : Finset (Set V) := insert e₃ (M.image edgeOf)
  have hC_cov : IsEdgeCover H (C : Set (Set V)) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | himg
      · exact hcov.1.1
      · obtain ⟨p, hpM, rfl⟩ := Finset.mem_image.mp himg
        dsimp only [edgeOf]
        rw [dite_eq_left hpM]
        exact (hM_shadow p hpM).choose_spec.1
    · intro v _
      rcases (hcov.2.2.2.2.2 v).mp (Set.mem_univ v) with hve₃ | ⟨p, hpM, hvp⟩
      · exact Set.mem_sUnion.mpr ⟨e₃, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hve₃⟩
      · refine Set.mem_sUnion.mpr ⟨edgeOf p,
          Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem edgeOf hpM)), ?_⟩
        dsimp only [edgeOf]
        rw [dite_eq_left hpM]
        exact (hM_shadow p hpM).choose_spec.2 v hvp
  have hC_card : C.card ≤ (Nat.card V - 1) / 2 := by
    calc C.card ≤ (M.image edgeOf).card + 1 := Finset.card_insert_le _ _
      _ ≤ M.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = (Nat.card V - 1) / 2 := hcard_M
  exact (edgeCoverNum_le_of_isEdgeCover hC_cov).trans hC_card

/-- A sequence of admissible additions reaching a factor-critical graph gives a saving. -/
theorem saving_of_sequence {V : Type*} [Fintype V] {H : Hypergraph V}
    (hcard : 1 < Nat.card V) (x : V) (t : ℕ) (G : Fin t → SimpleGraph V)
    (ht1 : 1 ≤ t) (hG0 : G ⟨0, by omega⟩ = initialShadowGraph H x)
    (hGfc : (G ⟨t - 1, by omega⟩).IsFactorCritical)
    (hGstep : ∀ (k : ℕ) (hk : k + 1 < t),
        let Gk := G ⟨k, Nat.lt_of_succ_lt hk⟩
        let Gk1 := G ⟨k + 1, hk⟩
        ((Gk.gallaiEdmondsA Finset.univ).card + 1 = (Gk.gallaiEdmondsComps Finset.univ).card ∧
          1 ≤ (Gk.gallaiEdmondsA Finset.univ).card) ∧
        ∃ u w : V,
          {u, w} ∈ E(H) ∧ ¬ Gk.Adj u w ∧
          Gk1 = Gk ⊔ SimpleGraph.fromEdgeSet {s(u, w)} ∧
          ∃ K ∈ Gk.gallaiEdmondsComps Finset.univ,
            3 ≤ K.card ∧ x ∉ K ∧ ((u ∈ K ∧ w ∉ K) ∨ (w ∈ K ∧ u ∉ K))) :
    edgeCoverNum H ≤ (Nat.card V - 1) / 2 := by
  refine saving_of_subsequence hcard x t G ht1 hG0.le ?_ hGfc hGstep
  rw [hG0]
  intro p hp
  induction p using Sym2.ind with
  | _ u v => exact initialShadowGraph_adj_of_mem_threeShadow hp

end Papers.arxiv_2606_16921
