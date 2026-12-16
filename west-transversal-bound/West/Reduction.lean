module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

/- Adapted from Google DeepMind's RankThreeReduction.lean, licensed under
the Apache License, Version 2.0. Changes generalize the Gallai–Edmonds
reduction to exact fractional covers with a weighted penalty. -/

public import West.Deficiency
public import Papers.arxiv_2606_16921.RankThreeReduction

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith

public section

namespace Papers.arxiv_2606_16921

open scoped Finset _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open _root_.SimpleGraph (matchedOn matchedOn_def)

/-- The local covering bound for factor-critical shadow graphs of penalty below one. -/
def WeightedLocal.{u} : Prop :=
  ∀ {V : Type u} [Finite V] (H : Hypergraph V),
    IsSpanning H → IsEdgeCovering H → HasMaxRankLe H 3 →
    (shadowGraph H).IsFactorCritical →
    (∃ f : Set V → ℝ, IsExactFracEdgeCover H f ∧ penalty H f < 1) →
    edgeCoverNum H ≤ (Nat.card V - 1) / 2

private lemma exists_finset_subset_edgeSet_cover_of_isMatchOn_full {V : Type*}
    {H : Hypergraph V} {S : Finset V} {m : V → Option V}
    (hm : (shadowGraph H).IsMatchOn S m) (hcard : matchedOn S m = S.card) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧ (S : Set V) ⊆ ⋃₀ (C : Set (Set V)) ∧
      2 * C.card ≤ S.card := by
  classical
  have hall : ∀ v ∈ S, (m v).isSome = true := fun v hv ↦
    (Finset.mem_filter.mp ((Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S)
      (by rw [← matchedOn_def, hcard])).symm ▸ hv : v ∈ S.filter (fun v ↦ (m v).isSome))).2
  let pairOf : V → Finset V := fun x ↦ ({x, (m x).getD x} : Finset V)
  let P : Finset (Finset V) := S.image pairOf
  have hpair_prop : ∀ x ∈ S, ∃ y ∈ S, m x = some y ∧ m y = some x ∧
      (shadowGraph H).Adj x y ∧ pairOf x = {x, y} := by
    intro x hx; obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp (hall x hx)
    exact ⟨y, (hm.1 x y hxy).2.1, hxy, hm.2 x y hxy, (hm.1 x y hxy).2.2, by simp [pairOf, hxy]⟩
  have hfiber : ∀ p ∈ P, (S.filter (fun x ↦ pairOf x = p)).card = 2 := by
    intro p hp; obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, hyS, hxy, hyx, hadj, hp_eq⟩ := hpair_prop x hxS
    have hpy_eq : pairOf y = {x, y} := by
      simp only [pairOf, hyx, Option.getD_some]; exact Finset.pair_comm y x
    have hfib_eq : S.filter (fun z ↦ pairOf z = pairOf x) = {x, y} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨_, hzp⟩ ↦ ?_, ?_⟩
      · rw [hp_eq] at hzp
        have hzin : z ∈ ({x, y} : Finset V) := hzp ▸ Finset.mem_insert_self z _
        simpa using hzin
      · rintro (rfl | rfl)
        · exact ⟨hxS, rfl⟩
        · exact ⟨hyS, hpy_eq.trans hp_eq.symm⟩
    rw [hfib_eq, Finset.card_pair hadj.ne]
  have hScard_eq : S.card = 2 * P.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := pairOf) (t := P)
      (fun x hx ↦ Finset.mem_image_of_mem pairOf hx),
      Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  have hex_edge : ∀ p : Finset V, ∃ e : Set V, p ∈ P → e ∈ E(H) ∧ (p : Set V) ⊆ e := by
    intro p; by_cases hp : p ∈ P
    · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y, _, _, _, hadj, hp_eq⟩ := hpair_prop x hxS
      obtain ⟨_, e, heE, _, hxe, hye⟩ := shadowGraph_adj_iff.mp hadj
      refine ⟨e, fun _ ↦ ⟨heE, fun z hz ↦ ?_⟩⟩
      rw [hp_eq] at hz; simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    · exact ⟨∅, fun h ↦ (hp h).elim⟩
  choose g hg using hex_edge
  refine ⟨P.image g, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact (hg p hpP).1
  · intro v hvS; have hpP := Finset.mem_image_of_mem pairOf hvS
    exact ⟨g (pairOf v), Finset.mem_coe.mpr (Finset.mem_image_of_mem g hpP),
      (hg (pairOf v) hpP).2 (by simp [pairOf])⟩
  · calc 2 * (P.image g).card ≤ 2 * P.card := Nat.mul_le_mul_left 2 Finset.card_image_le
      _ = S.card := hScard_eq.symm

private lemma exists_finset_subset_edgeSet_cover_erase_of_isFactorCritical
    {V : Type*} [Finite V] [DecidableEq V] {H : Hypergraph V} {K : Finset V} {v₀ : V}
    (hv₀K : v₀ ∈ K) (hfc : ((shadowGraph H).induce (K : Set V)).IsFactorCritical) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧
      ((K.erase v₀ : Finset V) : Set V) ⊆ ⋃₀ (C : Set (Set V)) ∧ 2 * C.card ≤ K.card - 1 := by
  classical
  cases nonempty_fintype V
  obtain ⟨m, hm_ind, hcard_ind⟩ :=
    (_root_.Papers.arxiv_2606_16921.SimpleGraph.isFactorCritical_iff_forall_exists_isMatchOn
      ((shadowGraph H).induce (K : Set V))).mp hfc ⟨v₀, hv₀K⟩
  let m' : V → Option V := fun v ↦ if hv : v ∈ K then (m ⟨v, hv⟩).map Subtype.val else none
  have hm' : (shadowGraph H).IsMatchOn (K.erase v₀) m' := by
    refine ⟨fun u w huw ↦ ?_, fun u w huw ↦ ?_⟩
    · simp only [m'] at huw; split_ifs at huw with hu
      cases hmu : m ⟨u, hu⟩ with
      | none => rw [hmu] at huw; cases huw
      | some y =>
        rw [hmu] at huw; simp only [Option.map_some, Option.some.injEq] at huw; subst huw
        have h1 := (hm_ind.1 ⟨u, hu⟩ y hmu).1; have h2 := (hm_ind.1 ⟨u, hu⟩ y hmu).2.1
        simp only [Finset.mem_erase, ne_eq, Subtype.mk.injEq] at h1 h2
        exact ⟨Finset.mem_erase.mpr ⟨h1.1, hu⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ h2.1 (Subtype.ext h), y.2⟩, (hm_ind.1 ⟨u, hu⟩ y hmu).2.2⟩
    · simp only [m'] at huw ⊢; split_ifs at huw with hu
      cases hmu : m ⟨u, hu⟩ with
      | none => rw [hmu] at huw; cases huw
      | some y =>
        rw [hmu] at huw; simp only [Option.map_some, Option.some.injEq] at huw
        have hyK : y.1 ∈ K := y.2
        rw [← huw]; simp [hyK, hm_ind.2 ⟨u, hu⟩ y hmu]
  have hcard' : matchedOn (K.erase v₀) m' = (K.erase v₀).card := by
    have hbij : (K.erase v₀).filter (fun v ↦ (m' v).isSome) =
        ((Finset.univ : Finset (K : Set V)).erase ⟨v₀, hv₀K⟩ |>.filter
          (fun x ↦ (m x).isSome)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_map, Finset.mem_univ,
        and_true, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨⟨hvne, hvK⟩, hs⟩ ↦ ⟨⟨v, hvK⟩, ⟨fun h ↦ hvne (congrArg Subtype.val h),
        by simpa [m', hvK] using hs⟩, rfl⟩,
        fun ⟨x, ⟨hxne, hs⟩, hvx⟩ ↦ ⟨⟨fun h ↦ hxne (Subtype.ext (hvx.trans h)), hvx ▸ x.2⟩,
          by subst hvx; simpa [m', x.2] using hs⟩⟩
    rw [matchedOn_def, hbij, Finset.card_map, ← matchedOn_def, hcard_ind,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Finset.card_erase_of_mem hv₀K]
  obtain ⟨C₁, hC₁E, hC₁cov, hC₁card⟩ :=
    exists_finset_subset_edgeSet_cover_of_isMatchOn_full hm' hcard'
  rw [Finset.card_erase_of_mem hv₀K] at hC₁card
  exact ⟨C₁, hC₁E, hC₁cov, hC₁card⟩

private lemma exists_finset_subset_edgeSet_cover_of_isFactorCritical {V : Type*} [Finite V]
    {H : Hypergraph V} (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    {K : Finset V} (hKne : K.Nonempty)
    (hfc : ((shadowGraph H).induce (K : Set V)).IsFactorCritical) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧ (K : Set V) ⊆ ⋃₀ (C : Set (Set V)) ∧
      2 * C.card ≤ K.card + 1 := by
  classical
  obtain ⟨v₀, hv₀K⟩ := hKne
  obtain ⟨C₁, hC₁E, hC₁cov, hC₁card⟩ :=
    exists_finset_subset_edgeSet_cover_erase_of_isFactorCritical hv₀K hfc
  obtain ⟨e₀, he₀E, hv₀e₀⟩ := hcov v₀ (hspan ▸ Set.mem_univ v₀)
  refine ⟨insert e₀ C₁, ?_, ?_, ?_⟩
  · intro e he; rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | heC₁
    · exact he₀E
    · exact hC₁E heC₁
  · intro v hvK; by_cases hvv₀ : v = v₀
    · exact ⟨e₀, Finset.mem_coe.mpr (Finset.mem_insert_self e₀ C₁), hvv₀ ▸ hv₀e₀⟩
    · obtain ⟨e, heC₁, hve⟩ := hC₁cov (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvv₀, hvK⟩))
      exact ⟨e, Finset.mem_coe.mpr (Finset.mem_insert_of_mem heC₁), hve⟩
  · have h1 := Finset.card_insert_le e₀ C₁; have h2 := Finset.card_pos.mpr ⟨v₀, hv₀K⟩; omega

/-- Extend the factor-critical covering bound to all spanning rank-three hypergraphs
by matching as many components with penalty at least one as possible. -/
theorem weighted_of_smaller.{u}
    {V : Type u} [Finite V]
    (hprop : ∀ {W : Type u} [Finite W] (J : Hypergraph W), Nat.card W ≤ Nat.card V →
      IsSpanning J → IsEdgeCovering J → HasMaxRankLe J 3 →
      (shadowGraph J).IsFactorCritical →
      (∃ g : Set W → ℝ, IsExactFracEdgeCover J g ∧ penalty J g < 1) →
      edgeCoverNum J ≤ (Nat.card W - 1) / 2)
    {H : Hypergraph V}
    (hrank : HasMaxRankLe H 3) (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    {f : Set V → ℝ} (hf : IsExactFracEdgeCover H f) :
    2 * (edgeCoverNum H : ℝ) ≤ (Nat.card V : ℝ) + penalty H f := by
  classical
  cases nonempty_fintype V
  let G := shadowGraph H
  let D := G.gallaiEdmondsD Finset.univ
  let A := G.gallaiEdmondsA Finset.univ
  let C := gallaiEdmondsC G Finset.univ
  let Comps := G.gallaiEdmondsComps Finset.univ
  obtain ⟨hCbasic, _, hCdisj, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
  let High : Finset (Finset V) := Comps.filter fun K ↦
    1 ≤ penalty (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f)
  let α := {K : Finset V // K ∈ Comps}
  let β := {a : V // a ∈ A}
  let R : α → β → Prop := gallaiEdmondsBipartiteAdj G Finset.univ
  have hRight : IsMatchable (ofBipartiteAdj R) (Set.range Sum.inr) := by
    rw [isMatchable_range_inr_ofBipartiteAdj_iff]
    by_cases hD : D.Nonempty
    · obtain ⟨v₀, hv₀D⟩ := hD
      have hv₀D' : v₀ ∈ (G.gallaiEdmondsComps Finset.univ).biUnion id := hCun.symm ▸ hv₀D
      obtain ⟨K₀, hK₀, _⟩ := Finset.mem_biUnion.mp hv₀D'
      obtain ⟨φ, v_of, hφinj, _, hv_prop⟩ := gallaiEdmonds_exists_matching_A_avoiding hK₀
      exact ⟨φ, hφinj, fun b ↦ ⟨v_of b, (hv_prop b).1, (hv_prop b).2⟩⟩
    · have hD0 : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
      have hA0 : A = ∅ := by ext a; simp [A, D, hD0]
      have hemp : IsEmpty β := ⟨fun b ↦ by have := b.2; simp [hA0] at this⟩
      exact ⟨IsEmpty.elim hemp, fun b ↦ IsEmpty.elim hemp b, fun b ↦ IsEmpty.elim hemp b⟩
  let d : ℕ := ⌊penalty H f⌋₊
  have hpenalty_nn : 0 ≤ penalty H f := penalty_nonneg hf
  let H_sub : Finset α := Finset.univ.filter fun K ↦ K.1 ∈ High
  have hdef_cond : ∀ S_sub ⊆ H_sub, S_sub.card ≤
      ((Finset.univ : Finset β).filter fun b ↦ ∃ a ∈ S_sub, R a b).card + d := by
    intro S_sub hS_sub
    let S : Finset (Finset V) := S_sub.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS_comps : ∀ K ∈ S, K ∈ Comps := by
      intro K hK; obtain ⟨K', _, rfl⟩ := Finset.mem_map.mp hK; exact K'.2
    have hS_high : ∀ K ∈ S,
        1 ≤ penalty (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f) := by
      intro K hK; obtain ⟨K', hK'S, rfl⟩ := Finset.mem_map.mp hK
      have hK'H : K' ∈ H_sub := hS_sub hK'S
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hK'H).2).2
    have hbound := west_deficiency_bound hrank hspan hf hS_comps hS_high
    let NA : Finset V := ((shadowGraph H).gallaiEdmondsA Finset.univ).filter fun u ↦
      ∃ K ∈ S, ∃ v ∈ K, (shadowGraph H).Adj v u
    have hNA_card :
        ((Finset.univ : Finset β).filter fun b ↦ ∃ a ∈ S_sub, R a b).card = NA.card := by
      have hmap : ((Finset.univ : Finset β).filter fun b ↦ ∃ a ∈ S_sub, R a b).map
          ⟨Subtype.val, Subtype.val_injective⟩ = NA := by
        ext u; simp only [NA, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, S]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨a, haA⟩, ⟨K', hK'S, v, hvK', hadj⟩, hau⟩
          exact ⟨hau ▸ haA, K'.1, ⟨K', hK'S, rfl⟩, v, hvK', hau ▸ hadj⟩
        · rintro ⟨huA, K, ⟨K', hK'S, rfl⟩, v, hvK', hadj⟩
          exact ⟨⟨u, huA⟩, ⟨K', hK'S, v, hvK', hadj⟩, rfl⟩
      rw [← hmap, Finset.card_map]
    have hScard : S.card = S_sub.card := Finset.card_map _
    rw [hNA_card, ← hScard]
    by_cases hle : S.card ≤ NA.card
    · omega
    · push Not at hle
      have hfloor : S.card - NA.card ≤ d :=
        Nat.le_floor (by rw [Nat.cast_sub (le_of_lt hle)]; linarith only [hbound])
      omega
  obtain ⟨B_sub, hBH, hB_match, _, hHB_le⟩ :=
    exists_isMatchable_subset_ofBipartiteAdj_of_forall_card_le_add R H_sub hdef_cond
  obtain ⟨I_sub, φ, hBI, hI_card, hφ_adj⟩ :=
    exists_finset_card_eq_and_equiv_of_isMatchable_ofBipartiteAdj hB_match hRight
  let I : Finset (Finset V) := I_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  let I_c : Finset (Finset V) := Comps \ I
  have hI_sub_Comps : I ⊆ Comps := fun K hK ↦ by
    obtain ⟨K', _, rfl⟩ := Finset.mem_map.mp hK; exact K'.2
  have hI_card_eq : I.card = A.card := by rw [Finset.card_map, hI_card, Fintype.card_coe]
  have hHigh_diff_le : ((I_c ∩ High).card : ℝ) ≤ penalty H f := by
    have hsub_B : I_c ∩ High ⊆ (H_sub \ B_sub).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro K hK; obtain ⟨hKIc, hKHigh⟩ := Finset.mem_inter.mp hK
      obtain ⟨hKComps, hKnI⟩ := Finset.mem_sdiff.mp hKIc
      exact Finset.mem_map.mpr ⟨⟨K, hKComps⟩, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKHigh⟩,
          fun hB ↦ hKnI (Finset.mem_map.mpr ⟨⟨K, hKComps⟩, hBI hB, rfl⟩)⟩, rfl⟩
    have hcard_le : (I_c ∩ High).card ≤ d := by
      have hsum_B : (H_sub \ B_sub).card + B_sub.card = H_sub.card :=
        Finset.card_sdiff_add_card_eq_card hBH
      calc (I_c ∩ High).card ≤ ((H_sub \ B_sub).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
            Finset.card_le_card hsub_B
        _ = (H_sub \ B_sub).card := Finset.card_map _
        _ ≤ d := by omega
    exact (Nat.cast_le.mpr hcard_le).trans (Nat.floor_le hpenalty_nn)
  have hex_va : ∀ b : β, ∃ v ∈ (φ b).1.1, G.Adj v b.1 := fun b ↦
    (gallaiEdmondsBipartiteAdj_iff G Finset.univ (φ b).1 b).mp (hφ_adj b)
  let v_of : β → V := fun b ↦ (hex_va b).choose
  have hex_edge_A : ∀ b : β, ∃ e ∈ E(H), v_of b ∈ e ∧ b.1 ∈ e := fun b ↦ by
    obtain ⟨_, e, heE, _, hv, hb⟩ := shadowGraph_adj_iff.mp (hex_va b).choose_spec.2
    exact ⟨e, heE, hv, hb⟩
  let C_A : Finset (Set V) := Finset.univ.image fun b : β ↦ (hex_edge_A b).choose
  have hCA_sub : (C_A : Set (Set V)) ⊆ E(H) := fun e he ↦ by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact (hex_edge_A b).choose_spec.1
  have hCA_card : C_A.card ≤ A.card := Finset.card_image_le.trans (by simp [β])
  have hex_cover_I : ∀ K : I_sub, ∃ C_K : Finset (Set V),
      (C_K : Set (Set V)) ⊆ E(H) ∧
      ((K.1.1.erase (v_of (φ.symm K)) : Finset V) : Set V) ⊆ ⋃₀ (C_K : Set (Set V)) ∧
      2 * C_K.card ≤ K.1.1.card - 1 := fun K ↦
    exists_finset_subset_edgeSet_cover_erase_of_isFactorCritical
      (by
        have h : v_of (φ.symm K) ∈ (φ (φ.symm K)).1.1 := (hex_va (φ.symm K)).choose_spec.1
        simpa [φ.apply_symm_apply K] using h)
      (gallaiEdmonds_comp_isFactorCritical K.1.2)
  let C_I : Finset (Set V) := Finset.univ.biUnion fun K : I_sub ↦ (hex_cover_I K).choose
  have hCI_sub : (C_I : Set (Set V)) ⊆ E(H) := fun e he ↦ by
    obtain ⟨K, _, heK⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he)
    exact (hex_cover_I K).choose_spec.1 heK
  have hCI_card : 2 * C_I.card ≤ (∑ K ∈ I, K.card) - I.card := by
    have h1 : C_I.card ≤ ∑ K : I_sub, (hex_cover_I K).choose.card := Finset.card_biUnion_le
    have h2 : 2 * ∑ K : I_sub, (hex_cover_I K).choose.card ≤ ∑ K : I_sub, (K.1.1.card - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun K _ ↦ (hex_cover_I K).choose_spec.2.2
    have hsum_eq : (∑ K : I_sub, (K.1.1.card - 1)) = ∑ K ∈ I, (K.card - 1) :=
      Finset.sum_bij (fun (K : I_sub) _ ↦ K.1.1)
        (fun K _ ↦ Finset.mem_map.mpr ⟨K.1, K.2, rfl⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
        (fun K hK ↦ by
          obtain ⟨K', hK'I, rfl⟩ := Finset.mem_map.mp hK
          exact ⟨⟨K', hK'I⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    rw [hsum_eq, Finset.sum_tsub_distrib _ fun K hK ↦ (hCbasic K (hI_sub_Comps hK)).1.card_pos,
      Finset.sum_const, smul_eq_mul, mul_one] at h2
    omega
  obtain ⟨M_C, hM_C⟩ := gallaiEdmonds_C_has_perfectMatching G Finset.univ
  obtain ⟨m_C, hm_C, hcard_C⟩ := (exists_isPerfectMatching_iff_exists_isMatchOn G C).mp ⟨M_C, hM_C⟩
  obtain ⟨C_C, hCC_sub, hCC_cov, hCC_card⟩ :=
    exists_finset_subset_edgeSet_cover_of_isMatchOn_full hm_C hcard_C
  have hex_cover_High : ∀ K : Finset V, ∃ C_K : Finset (Set V), K ∈ I_c ∩ High →
      (C_K : Set (Set V)) ⊆ E(H) ∧ (K : Set V) ⊆ ⋃₀ (C_K : Set (Set V)) ∧
      2 * C_K.card ≤ K.card + 1 := by
    intro K; by_cases hK : K ∈ I_c ∩ High
    · have hKComps : K ∈ Comps := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hK).1).1
      obtain ⟨C_K, h1, h2, h3⟩ := exists_finset_subset_edgeSet_cover_of_isFactorCritical hspan hcov
        (hCbasic K hKComps).1 (gallaiEdmonds_comp_isFactorCritical hKComps)
      exact ⟨C_K, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h ↦ (hK h).elim⟩
  choose gHigh hgHigh using hex_cover_High
  let C_High : Finset (Set V) := (I_c ∩ High).biUnion gHigh
  have hCHigh_sub : (C_High : Set (Set V)) ⊆ E(H) := fun e he ↦ by
    obtain ⟨K, hK, heK⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he); exact (hgHigh K hK).1 heK
  have hCHigh_card : 2 * C_High.card ≤ (∑ K ∈ I_c ∩ High, K.card) + (I_c ∩ High).card := by
    have h1 : C_High.card ≤ ∑ K ∈ I_c ∩ High, (gHigh K).card := Finset.card_biUnion_le
    have h2 : 2 * ∑ K ∈ I_c ∩ High, (gHigh K).card ≤ ∑ K ∈ I_c ∩ High, (K.card + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun K hK ↦ (hgHigh K hK).2.2
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h2; omega
  have hex_cover_Low : ∀ K : Finset V, ∃ C_K : Finset (Set V), K ∈ I_c \ High →
      (C_K : Set (Set V)) ⊆ E(H) ∧ (K : Set V) ⊆ ⋃₀ (C_K : Set (Set V)) ∧
      2 * C_K.card ≤ K.card - 1 := by
    intro K; by_cases hK : K ∈ I_c \ High
    · obtain ⟨hKIc, hKnHigh⟩ := Finset.mem_sdiff.mp hK
      have hKComps : K ∈ Comps := (Finset.mem_sdiff.mp hKIc).1
      have hlow_lt :
          penalty (traceSubtype H (K : Set V)) (traceWeight H (K : Set V) f) < 1 :=
        lt_of_not_ge fun hle ↦ hKnHigh (Finset.mem_filter.mpr ⟨hKComps, hle⟩)
      have hfc_trace : (shadowGraph (traceSubtype H (K : Set V))).IsFactorCritical := by
        rw [HasMaxRankLe.traceSubtype_shadowGraph_eq_shadowGraph_induce hrank (K : Set V)]
        exact gallaiEdmonds_comp_isFactorCritical hKComps
      have hrho_le : edgeCoverNum (traceSubtype H (K : Set V)) ≤ (Nat.card (K : Set V) - 1) / 2 :=
        hprop (traceSubtype H (K : Set V))
          (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
          (traceSubtype_isSpanning_of_subset (by rw [hspan]; exact Set.subset_univ _))
          (IsEdgeCovering.traceSubtype hcov (K : Set V))
          (HasMaxRankLe.traceSubtype hrank (K : Set V))
          hfc_trace ⟨_, IsExactFracEdgeCover.traceWeight hf (K : Set V), hlow_lt⟩
      obtain ⟨C_K, hsub, hcovK, hcardK⟩ :=
        exists_finset_subset_edgeSet_cover_of_traceSubtype (K : Set V)
          (by rw [hspan]; exact Set.subset_univ _) hcov
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hrho_le
      have hle_div : C_K.card ≤ (K.card - 1) / 2 := hcardK.trans hrho_le
      exact ⟨C_K, fun _ ↦ ⟨hsub, hcovK, by omega⟩⟩
    · exact ⟨∅, fun h ↦ (hK h).elim⟩
  choose gLow hgLow using hex_cover_Low
  let C_Low : Finset (Set V) := (I_c \ High).biUnion gLow
  have hCLow_sub : (C_Low : Set (Set V)) ⊆ E(H) := fun e he ↦ by
    obtain ⟨K, hK, heK⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he); exact (hgLow K hK).1 heK
  have hCLow_card : 2 * C_Low.card ≤ (∑ K ∈ I_c \ High, K.card) - (I_c \ High).card := by
    have h1 : C_Low.card ≤ ∑ K ∈ I_c \ High, (gLow K).card := Finset.card_biUnion_le
    have h2 : 2 * ∑ K ∈ I_c \ High, (gLow K).card ≤ ∑ K ∈ I_c \ High, (K.card - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun K hK ↦ (hgLow K hK).2.2
    have h3 : (∑ K ∈ I_c \ High, (K.card - 1)) =
        (∑ K ∈ I_c \ High, K.card) - (I_c \ High).card := by
      rw [Finset.sum_tsub_distrib (s := I_c \ High) (f := fun K ↦ K.card) (g := fun _ ↦ 1)
        fun K hK ↦ (hCbasic K (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hK).1).1).1.card_pos,
        Finset.sum_const, smul_eq_mul, mul_one]
    omega
  let C_all : Finset (Set V) := C_A ∪ C_I ∪ C_C ∪ C_High ∪ C_Low
  have hCall_cov : IsEdgeCover H (C_all : Set (Set V)) := by
    have hmem_all : ∀ {e}, e ∈ C_A ∨ e ∈ C_I ∨ e ∈ C_C ∨ e ∈ C_High ∨ e ∈ C_Low → e ∈ C_all := by
      intro e h; simp only [C_all, Finset.mem_union]; tauto
    refine ⟨?_, fun v _ ↦ ?_⟩
    · intro e he; simp only [C_all, Finset.coe_union, Set.mem_union] at he
      rcases he with (((he | he) | he) | he) | he
      · exact hCA_sub he
      · exact hCI_sub he
      · exact hCC_sub he
      · exact hCHigh_sub he
      · exact hCLow_sub he
    · by_cases hvD : v ∈ D
      · have hvD' : v ∈ (G.gallaiEdmondsComps Finset.univ).biUnion id := by rw [hCun]; exact hvD
        obtain ⟨K, hKComps, hvK⟩ := Finset.mem_biUnion.mp hvD'
        by_cases hKI : K ∈ I
        · obtain ⟨K', hK'I, rfl⟩ := Finset.mem_map.mp hKI
          let Ksub : I_sub := ⟨K', hK'I⟩
          by_cases hvv : v = v_of (φ.symm Ksub)
          · exact ⟨(hex_edge_A (φ.symm Ksub)).choose, Finset.mem_coe.mpr (hmem_all
              (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
              hvv ▸ (hex_edge_A (φ.symm Ksub)).choose_spec.2.1⟩
          · have hvKsub : v ∈ Ksub.1.1 := hvK
            obtain ⟨e, heK, hve⟩ := (hex_cover_I Ksub).choose_spec.2.1
              (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvv, hvKsub⟩))
            exact ⟨e, Finset.mem_coe.mpr (hmem_all (Or.inr (Or.inl (Finset.mem_biUnion.mpr
              ⟨Ksub, Finset.mem_univ _, Finset.mem_coe.mp heK⟩)))), hve⟩
        · have hKIc : K ∈ I_c := Finset.mem_sdiff.mpr ⟨hKComps, hKI⟩
          by_cases hKHigh : K ∈ High
          · obtain ⟨e, heK, hve⟩ := (hgHigh K (Finset.mem_inter.mpr ⟨hKIc, hKHigh⟩)).2.1 hvK
            exact ⟨e, Finset.mem_coe.mpr (hmem_all (Or.inr (Or.inr (Or.inr (Or.inl
              (Finset.mem_biUnion.mpr ⟨K, Finset.mem_inter.mpr ⟨hKIc, hKHigh⟩,
                Finset.mem_coe.mp heK⟩)))))), hve⟩
          · obtain ⟨e, heK, hve⟩ := (hgLow K (Finset.mem_sdiff.mpr ⟨hKIc, hKHigh⟩)).2.1 hvK
            exact ⟨e, Finset.mem_coe.mpr (hmem_all (Or.inr (Or.inr (Or.inr (Or.inr
              (Finset.mem_biUnion.mpr ⟨K, Finset.mem_sdiff.mpr ⟨hKIc, hKHigh⟩,
                Finset.mem_coe.mp heK⟩)))))), hve⟩
      · by_cases hvA : v ∈ A
        · exact ⟨(hex_edge_A ⟨v, hvA⟩).choose, Finset.mem_coe.mpr (hmem_all
            (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))),
            (hex_edge_A ⟨v, hvA⟩).choose_spec.2.2⟩
        · obtain ⟨e, heC, hve⟩ := hCC_cov (mem_gallaiEdmondsC.mpr ⟨Finset.mem_univ v, hvD, hvA⟩)
          exact ⟨e, Finset.mem_coe.mpr (hmem_all (Or.inr (Or.inr (Or.inl
            (Finset.mem_coe.mp heC))))), hve⟩
  have hCall_card : C_all.card ≤ C_A.card + C_I.card + C_C.card + C_High.card + C_Low.card := by
    have h1 := Finset.card_union_le (C_A ∪ C_I ∪ C_C ∪ C_High) C_Low
    have h2 := Finset.card_union_le (C_A ∪ C_I ∪ C_C) C_High
    have h3 := Finset.card_union_le (C_A ∪ C_I) C_C
    have h4 := Finset.card_union_le C_A C_I
    dsimp only [C_all] at *; omega
  have hD_sum : D.card = ∑ K ∈ Comps, K.card := by
    dsimp only [D, Comps]; rw [← hCun, Finset.card_biUnion hCdisj]; rfl
  have hComps_sum : (∑ K ∈ Comps, K.card) =
      (∑ K ∈ I, K.card) + (∑ K ∈ I_c ∩ High, K.card) + (∑ K ∈ I_c \ High, K.card) := by
    have h1 : (∑ K ∈ Comps, K.card) = (∑ K ∈ I, K.card) + ∑ K ∈ I_c, K.card := by
      rw [← Finset.union_sdiff_of_subset hI_sub_Comps, Finset.sum_union Finset.disjoint_sdiff]
    have h2 : (∑ K ∈ I_c, K.card) = (∑ K ∈ I_c ∩ High, K.card) + ∑ K ∈ I_c \ High, K.card := by
      conv_lhs => rw [← Finset.sdiff_union_inter I_c High]
      rw [Finset.sum_union (Finset.disjoint_sdiff_inter I_c High), add_comm]
    omega
  have hV_sum : D.card + A.card + C.card = Fintype.card V :=
    SimpleGraph.gallaiEdmonds_card_sum G Finset.univ
  have hrho_nat : edgeCoverNum H ≤ C_all.card := edgeCoverNum_le_of_isEdgeCover hCall_cov
  have h2rho : 2 * edgeCoverNum H ≤ Fintype.card V + (I_c ∩ High).card := by
    have hI_le_sum : I.card ≤ ∑ K ∈ I, K.card := by
      calc I.card = ∑ _ ∈ I, 1 := by simp
        _ ≤ ∑ K ∈ I, K.card := Finset.sum_le_sum fun K hK ↦ (hCbasic K (hI_sub_Comps hK)).1.card_pos
    have hLow_le_sum : (I_c \ High).card ≤ ∑ K ∈ I_c \ High, K.card := by
      calc (I_c \ High).card = ∑ _ ∈ I_c \ High, 1 := by simp
        _ ≤ ∑ K ∈ I_c \ High, K.card := Finset.sum_le_sum fun K hK ↦
            (hCbasic K (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hK).1).1).1.card_pos
    omega
  rw [Nat.card_eq_fintype_card]
  have hcast : 2 * (edgeCoverNum H : ℝ) ≤ (Fintype.card V : ℝ) + ((I_c ∩ High).card : ℝ) := by
    exact_mod_cast h2rho
  exact hcast.trans (add_le_add le_rfl hHigh_diff_le)

/-- The unrestricted version of the weighted reduction. -/
theorem weighted_of_local.{u}
    (hprop : WeightedLocal.{u}) {V : Type u} [Finite V] {H : Hypergraph V}
    (hrank : HasMaxRankLe H 3) (hspan : IsSpanning H) (hcov : IsEdgeCovering H)
    {f : Set V → ℝ} (hf : IsExactFracEdgeCover H f) :
    2 * (edgeCoverNum H : ℝ) ≤ (Nat.card V : ℝ) + penalty H f := by
  exact weighted_of_smaller (fun J _ ↦ hprop J) hrank hspan hcov hf

end Papers.arxiv_2606_16921
