module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import West.PartialBase
public import West.Minimal

/-! # Covers of components in partial shadows

Adapted from Google DeepMind's MinimalCounterexample.lean (Apache License, Version 2.0).
The threshold here uses the weighted penalty. The component cover may include a specified edge.
-/

@[expose] public section

namespace Papers.arxiv_2606_16921

open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open _root_.SimpleGraph (matchedOn matchedOn_def even_matchedOn unmatchedOn unmatchedOn_def
  matchedOn_add_unmatchedOn)

universe u

/-- Every edge of `G ≤ shadowGraph H` lifts to a hyperedge of `H` containing both endpoints. -/
private lemma exists_mem_edgeSet_of_adj {V : Type*} {H : Hypergraph V} {G : SimpleGraph V}
    (hG_le : G ≤ shadowGraph H) {u v : V} (hadj : G.Adj u v) :
    ∃ e ∈ E(H), u ∈ e ∧ v ∈ e := by
  obtain ⟨_, e, he, _, hu, hv⟩ := shadowGraph_adj_iff.mp (hG_le hadj)
  exact ⟨e, he, hu, hv⟩

/-- A full matching `m` of `G ≤ shadowGraph H` on a finite set `S` lifts to at most `S.card / 2`
hyperedges of `H` covering `S`. -/
lemma west_full_cover {V : Type*} {H : Hypergraph V}
    {G : SimpleGraph V} (hG_le : G ≤ shadowGraph H) {S : Finset V} {m : V → Option V}
    (hm : G.IsMatchOn S m) (hm_card : matchedOn S m = S.card) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧ (S : Set V) ⊆ ⋃₀ (C : Set (Set V)) ∧
      C.card ≤ S.card / 2 := by
  classical
  have hall : ∀ x ∈ S, ∃ y ∈ S, m x = some y := by
    intro x hx
    have hsub : S.filter (fun z ↦ (m z).isSome) = S :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [← matchedOn_def, hm_card])
    have hx' : x ∈ S.filter (fun z ↦ (m z).isSome) := by rwa [hsub]
    obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hx').2
    exact ⟨y, (hm.1 x y hxy).2.1, hxy⟩
  let edgeOfSym2 : Sym2 V → Set V := fun p ↦
    if h : G.Adj p.out.1 p.out.2 then (exists_mem_edgeSet_of_adj hG_le h).choose else ∅
  have hedgeOfSym2_spec : ∀ {u v : V}, G.Adj u v →
      edgeOfSym2 s(u, v) ∈ E(H) ∧ u ∈ edgeOfSym2 s(u, v) := by
    intro u v huv
    have hout : s(s(u, v).out.1, s(u, v).out.2) = s(u, v) := Quot.out_eq s(u, v)
    have hadj_out : G.Adj s(u, v).out.1 s(u, v).out.2 := by
      rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2]
      · rw [h1, h2]; exact huv.symm
    have heq : edgeOfSym2 s(u, v) = (exists_mem_edgeSet_of_adj hG_le hadj_out).choose :=
      dite_eq_left hadj_out
    let E := (exists_mem_edgeSet_of_adj hG_le hadj_out).choose
    have hspec := (exists_mem_edgeSet_of_adj hG_le hadj_out).choose_spec
    have hu_mem : u ∈ E := by
      rcases Sym2.eq_iff.mp hout with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [← h1]; exact hspec.2.1
      · rw [← h2]; exact hspec.2.2
    exact ⟨heq ▸ hspec.1, heq ▸ hu_mem⟩
  let liftE : V → Set V := fun x ↦
    match m x with
    | some y => edgeOfSym2 s(x, y)
    | none => ∅
  let C : Finset (Set V) := S.image liftE
  refine ⟨C, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    obtain ⟨y, _, hxy⟩ := hall x hxS
    dsimp only [liftE]; rw [hxy]
    exact (hedgeOfSym2_spec (hm.1 x y hxy).2.2).1
  · intro x hxS
    have hxS' : x ∈ S := Finset.mem_coe.mp hxS
    obtain ⟨y, _, hxy⟩ := hall x hxS'
    refine ⟨liftE x, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hxS', rfl⟩), ?_⟩
    dsimp only [liftE]; rw [hxy]
    exact (hedgeOfSym2_spec (hm.1 x y hxy).2.2).2
  · have hfiber : ∀ e ∈ C, 2 ≤ (S.filter fun x ↦ liftE x = e).card := by
      intro e he
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨y, hyS, hxy⟩ := hall x hxS
      have hxy_ne : x ≠ y := G.ne_of_adj (hm.1 x y hxy).2.2
      have hsub2 : ({x, y} : Finset V) ⊆ S.filter fun z ↦ liftE z = liftE x := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨hxS, rfl⟩
        · rw [Finset.mem_singleton] at hz'
          refine Finset.mem_filter.mpr ⟨hz' ▸ hyS, ?_⟩
          rw [hz']
          dsimp only [liftE]
          rw [hm.2 x y hxy, hxy]
          dsimp only
          rw [Sym2.eq_swap]
      calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy_ne).symm
        _ ≤ (S.filter fun z ↦ liftE z = liftE x).card := Finset.card_le_card hsub2
    have hpart : S.card = ∑ e ∈ C, (S.filter fun x ↦ liftE x = e).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp only [C, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hx ↦ ⟨liftE x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      · intro e₁ _ e₂ _ hne
        exact Finset.disjoint_left.mpr fun x h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum : 2 * C.card ≤ S.card := by
      calc 2 * C.card = ∑ _ ∈ C, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ C, (S.filter fun x ↦ liftE x = e).card := Finset.sum_le_sum hfiber
        _ = S.card := hpart.symm
    omega

/-- Claim `cl:Low`: every Gallai–Edmonds odd component `K` with restricted penalty
`< 1` can be covered by at most `(K.card - 1) / 2` hyperedges of `H`. -/
lemma west_low_cover {V : Type u} [Fintype V] {H : Hypergraph V}
    (hmin : IsMinimalWestCounterexample H) {f : Set V → ℝ}
    (hf_exact : IsExactFracEdgeCover H f) {G : SimpleGraph V}
    (hG_le : G ≤ shadowGraph H) (hG_not_fc : ¬ G.IsFactorCritical)
    {K : Finset V} (hK : K ∈ G.gallaiEdmondsComps Finset.univ)
    (hlow : ¬ westIsHighComp H f K) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧ (K : Set V) ⊆ ⋃₀ (C : Set (Set V)) ∧
      C.card ≤ (K.card - 1) / 2 := by
  classical
  obtain ⟨hspan, hcov, hrank, _, _, _⟩ := hmin.1
  let HK := traceSubtype H (K : Set V)
  have hK_lt : Nat.card (K : Set V) < Nat.card V := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
    refine lt_of_le_of_ne K.card_le_univ fun heq ↦ hG_not_fc ?_
    have hKuniv : K = Finset.univ := Finset.eq_univ_of_card K heq
    have hfcK : (G.induce (K : Set V)).IsFactorCritical :=
      gallaiEdmonds_comp_isFactorCritical hK
    refine (isFactorCritical_iff_forall_exists_isMatchOn G).mpr fun v ↦ ?_
    have hvK : v ∈ K := hKuniv ▸ Finset.mem_univ v
    have hcompl : (({⟨v, hvK⟩}ᶜ : Set (K : Set V))) =
        ((Finset.univ.erase (⟨v, hvK⟩ : (K : Set V)) : Finset (K : Set V)) : Set (K : Set V)) := by
      ext z; simp
    have hfcK_v := hfcK ⟨v, hvK⟩
    rw [hcompl] at hfcK_v
    obtain ⟨mK, hmK, hmK_card⟩ :=
      (exists_isPerfectMatching_iff_exists_isMatchOn
        (G.induce (K : Set V)) (Finset.univ.erase ⟨v, hvK⟩)).mp hfcK_v
    let m : V → Option V := fun u ↦
      if hu : u ∈ K then (mK ⟨u, hu⟩).map Subtype.val else none
    refine ⟨m, ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩, ?_⟩
    · by_cases ha : a ∈ K
      · simp only [m, ha, ↓reduceDIte, Option.map_eq_some_iff] at hab
        obtain ⟨b', hab', rfl⟩ := hab
        have hstep := (hmK.1 ⟨a, ha⟩ b' hab')
        have ha_ne : a ≠ v := fun h ↦
          (Finset.mem_erase.mp hstep.1).1 (Subtype.ext h)
        have hb_ne : b'.1 ≠ v := fun h ↦
          (Finset.mem_erase.mp hstep.2.1).1 (Subtype.ext h)
        exact ⟨Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a⟩,
          Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ b'.1⟩, hstep.2.2⟩
      · simp only [m, ha, ↓reduceDIte] at hab; cases hab
    · by_cases ha : a ∈ K
      · simp only [m, ha, ↓reduceDIte, Option.map_eq_some_iff] at hab
        obtain ⟨b', hab', rfl⟩ := hab
        have hb'K : b'.1 ∈ K := b'.2
        simp only [m, hb'K, ↓reduceDIte, hmK.2 ⟨a, ha⟩ b' hab', Option.map_some]
      · simp only [m, ha, ↓reduceDIte] at hab; cases hab
    · rw [matchedOn_def]
      have her_v : (Finset.univ.erase v).card = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      rw [matchedOn_def, Finset.card_erase_of_mem (Finset.mem_univ (⟨v, hvK⟩ : (K : Set V))),
        Finset.card_univ, Fintype.card_subtype] at hmK_card
      simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter] at hmK_card
      have hcard_bij :
          ((Finset.univ.erase v).filter fun z ↦ (m z).isSome).card =
          ((Finset.univ.erase (⟨v, hvK⟩ : (K : Set V))).filter fun z ↦ (mK z).isSome).card := by
        refine Finset.card_bij (fun z hz ↦ ⟨z, hKuniv ▸ Finset.mem_univ z⟩)
          (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun z hz ↦ ?_)
        · obtain ⟨hz_er, hsome⟩ := Finset.mem_filter.mp hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hz_er).1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, ?_⟩
          simpa [m, hKuniv ▸ Finset.mem_univ z] using hsome
        · obtain ⟨hz_er, hsome⟩ := Finset.mem_filter.mp hz
          refine ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hz_er).1 (Subtype.ext h), Finset.mem_univ _⟩, ?_⟩, rfl⟩
          simpa [m, z.2] using hsome
      omega
  have hnot_ce : ¬ IsWestCounterexample HK := fun hceK ↦
    not_lt_of_ge (hmin.2 HK hceK) hK_lt
  have hfc_HK : (shadowGraph HK).IsFactorCritical := by
    refine IsFactorCritical.mono ?_ (gallaiEdmonds_comp_isFactorCritical hK)
    exact le_trans (fun _ _ hadj ↦ hG_le hadj)
      (shadowGraph_induce_le_traceSubtype_shadowGraph hrank (K : Set V))
  have hK_sub_V : (K : Set V) ⊆ V(H) := by
    rw [hspan]; exact Set.subset_univ _
  have hcov_num : edgeCoverNum HK ≤ (K.card - 1) / 2 := by
    by_contra hgt
    have hceK : IsWestCounterexample HK :=
      ⟨traceSubtype_isSpanning_of_subset hK_sub_V,
        IsEdgeCovering.traceSubtype hcov (K : Set V),
        HasMaxRankLe.traceSubtype hrank (K : Set V),
        hfc_HK,
        ⟨traceWeight H (K : Set V) f, IsExactFracEdgeCover.traceWeight hf_exact (K : Set V),
          lt_of_not_ge hlow⟩,
        fun hle ↦ hgt (by rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hle)⟩
    exact hnot_ce hceK
  obtain ⟨C, hCE, hCK, hCcard⟩ :=
    exists_finset_subset_edgeSet_cover_of_traceSubtype (K : Set V) hK_sub_V hcov
  exact ⟨C, hCE, hCK, hCcard.trans hcov_num⟩


theorem west_erase_cover {V : Type*} [Fintype V] [DecidableEq V] {H : Hypergraph V}
    {G : SimpleGraph V}
    (hG_le : G ≤ shadowGraph H) {K : Finset V} (hK : K ∈ G.gallaiEdmondsComps Finset.univ)
    {v : V} (hv : v ∈ K) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧
      ((K.erase v : Finset V) : Set V) ⊆ ⋃₀ (C : Set (Set V)) ∧ 2 * C.card + 1 ≤ K.card := by
  classical
  have hm : ∃ m : V → Option V, G.IsMatchOn (K.erase v) m ∧
      matchedOn (K.erase v) m = (K.erase v).card := by
    have hfcK : (G.induce (K : Set V)).IsFactorCritical :=
      gallaiEdmonds_comp_isFactorCritical hK
    rw [← exists_isPerfectMatching_iff_exists_isMatchOn G (K.erase v)]
    let e : (G.induce (K : Set V)).induce ({⟨v, hv⟩}ᶜ : Set (K : Set V)) ≃g
        G.induce ((K.erase v : Finset V) : Set V) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨x.1.1, Finset.mem_erase.mpr
              ⟨fun h ↦ x.2 (Subtype.ext h), x.1.2⟩⟩
            invFun := fun y ↦ ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩, fun h ↦
              (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    exact (exists_isPerfectMatching_iff_of_iso e).mp (hfcK ⟨v, hv⟩)
  obtain ⟨m, hm, hc⟩ := hm
  obtain ⟨C, hC, hcov, hcard⟩ := west_full_cover hG_le hm hc
  rw [Finset.card_erase_of_mem hv] at hcard
  have hpos := Finset.card_pos.mpr (show K.Nonempty from ⟨v, hv⟩)
  exact ⟨C, hC, hcov, by omega⟩

theorem west_component_cover {V : Type*} [Fintype V] {H : Hypergraph V} {G : SimpleGraph V}
    (hG_le : G ≤ shadowGraph H) {K : Finset V} (hK : K ∈ G.gallaiEdmondsComps Finset.univ)
    {v : V} (hv : v ∈ K) {e : Set V} (he : e ∈ E(H)) (hve : v ∈ e) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧
      ((K : Set V) ∪ e) ⊆ ⋃₀ (C : Set (Set V)) ∧ 2 * C.card ≤ K.card + 1 := by
  classical
  obtain ⟨C, hC, hcov, hcard⟩ := west_erase_cover hG_le hK hv
  refine ⟨insert e C, ?_, ?_, by have := Finset.card_insert_le e C; omega⟩
  · simpa using Set.insert_subset he hC
  · intro x hx
    by_cases hxe : x ∈ e
    · exact ⟨e, Finset.mem_insert_self _ _, hxe⟩
    obtain ⟨d, hd, hxd⟩ := hcov (Finset.mem_erase.mpr
      ⟨fun h : x = v ↦ hxe (h ▸ hve), hx.resolve_right hxe⟩)
    exact ⟨d, Finset.mem_insert_of_mem hd, hxd⟩

end Papers.arxiv_2606_16921
