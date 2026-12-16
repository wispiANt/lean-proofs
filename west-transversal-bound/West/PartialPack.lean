module

public import West.PartialCover
import Mathlib.Combinatorics.Hall.Basic

/-! # Covering components and selected neighbors

A matched expensive component covers its assigned neighbor at no additional cost.
-/

public section
namespace Papers.arxiv_2606_16921
open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

universe u
variable {V : Type u} [Fintype V] {H : Hypergraph V} {G : SimpleGraph V}
    {f : Set V → ℝ} {U B : Finset (Finset V)}

theorem west_pack (hmin : IsMinimalWestCounterexample H)
    (hf : IsExactFracEdgeCover H f) (hle : G ≤ shadowGraph H) (hnfc : ¬ G.IsFactorCritical)
    (hU : U ⊆ G.gallaiEdmondsComps Finset.univ) (hB : B ⊆ U)
    (hhigh : B ⊆ westHighComps H f G) (φ : B → V)
    (hφ : ∀ K, ∃ v ∈ K.val, G.Adj v (φ K)) :
    ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧
      (∀ K ∈ U, (K : Set V) ⊆ ⋃₀ (C : Set (Set V))) ∧
      (∀ K, φ K ∈ ⋃₀ (C : Set (Set V))) ∧
      2 * C.card + U.card ≤ (∑ K ∈ U, K.card) +
        2 * (by classical exact (U.filter (westIsHighComp H f)).card : ℕ) := by
  classical
  have hlocal : ∀ K : U, ∃ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) ∧
      (K.val : Set V) ⊆ ⋃₀ (C : Set (Set V)) ∧
      (∀ h : K.val ∈ B, φ ⟨K.val, h⟩ ∈ ⋃₀ (C : Set (Set V))) ∧
      2 * C.card + 1 ≤ K.val.card + 2 * (if westIsHighComp H f K.val then 1 else 0) := by
    intro K
    have hK := hU K.property
    by_cases hh : westIsHighComp H f K.val
    · have hex : ∃ v ∈ K.val, ∃ e ∈ E(H), v ∈ e ∧ ∀ h : K.val ∈ B, φ ⟨K.val, h⟩ ∈ e := by
        by_cases hb : K.val ∈ B
        · obtain ⟨v, hv, ha⟩ := hφ ⟨K.val, hb⟩
          obtain ⟨_, e, he, _, hve, hae⟩ := shadowGraph_adj_iff.mp (hle ha)
          exact ⟨v, hv, e, he, hve, fun _ ↦ hae⟩
        · obtain ⟨v, hv⟩ := ((G.gallaiEdmondsComps_props Finset.univ).1 _ hK).1
          obtain ⟨e, he, hve⟩ := hmin.1.2.1 v (hmin.1.1 ▸ Set.mem_univ v)
          exact ⟨v, hv, e, he, hve, fun h ↦ (hb h).elim⟩
      obtain ⟨v, hv, e, he, hve, hae⟩ := hex
      obtain ⟨C, hC, hc, hn⟩ := west_component_cover hle hK hv he hve
      exact ⟨C, hC, fun _ hx ↦ hc (Or.inl hx), fun h ↦ hc (Or.inr (hae h)),
        by rw [ite_eq_left hh]; omega⟩
    · obtain ⟨C, hC, hc, hn⟩ := west_low_cover hmin hf hle hnfc hK hh
      have hp := ((G.gallaiEdmondsComps_props Finset.univ).1 _ hK).1.card_pos
      exact ⟨C, hC, hc, fun h ↦ (hh (Finset.mem_filter.mp (hhigh h)).2).elim, by omega⟩
  choose c hsub hcov hadj hnum using hlocal
  let C := U.attach.biUnion c
  have hj : ∀ K : U, ⋃₀ (c K : Set (Set V)) ⊆ ⋃₀ (C : Set (Set V)) := by
    intro K
    exact Set.sUnion_mono fun e he ↦ Finset.mem_biUnion.mpr ⟨K, Finset.mem_attach _ _, he⟩
  refine ⟨C, ?_, fun K h ↦ (hcov ⟨K, h⟩).trans (hj _),
    fun K ↦ hj ⟨K.val, hB K.property⟩ (hadj _ K.property), ?_⟩
  · intro e he
    obtain ⟨K, _, he⟩ := Finset.mem_biUnion.mp he
    exact hsub K he
  · have hs := Finset.sum_le_sum (s := U.attach) fun K _ ↦ hnum K
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_attach,
      Finset.sum_attach U Finset.card,
      Finset.sum_attach U (fun K ↦ if westIsHighComp H f K then 1 else (0 : ℕ)),
      Finset.sum_boole, Nat.cast_id] at hs
    have hcc : C.card ≤ ∑ K ∈ U.attach, (c K).card := Finset.card_biUnion_le
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcc) _).trans hs

omit [Fintype V] in
lemma west_match {Y : Finset V} {d : ℕ}
    (hd : ∀ T ⊆ U, T.card ≤ (by classical exact
      (Y.filter fun a ↦ ∃ K ∈ T, ∃ v ∈ K, G.Adj v a).card : ℕ) + d) :
    ∃ B ⊆ U, ∃ φ : B → V, Function.Injective φ ∧ (∀ K, φ K ∈ Y) ∧
      (∀ K, ∃ v ∈ K.val, G.Adj v (φ K)) ∧ U.card ≤ B.card + d := by
  classical
  let t : U → Finset (V ⊕ Fin d) := fun K ↦
    ((Y.filter fun a ↦ ∃ v ∈ K.val, G.Adj v a).map .inl) ∪ (Finset.univ.map .inr)
  have h : ∀ T : Finset U, T.card ≤ (T.biUnion t).card := by
    intro T
    rcases T.eq_empty_or_nonempty with rfl | ⟨L, hl⟩
    · simp
    let M := T.image Subtype.val
    have hm : M ⊆ U := by
      intro K hk
      obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hk
      exact K.property
    let Z := Y.filter fun a ↦ ∃ K ∈ M, ∃ v ∈ K, G.Adj v a
    have hs : Z.map .inl ∪ ((Finset.univ : Finset (Fin d)).map .inr) ⊆ T.biUnion t := by
      intro a ha
      rcases Finset.mem_union.mp ha with hz | hz
      · obtain ⟨a, haZ, rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨hy, K, hk, hv⟩ := Finset.mem_filter.mp haZ
        obtain ⟨K, hkT, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_biUnion.mpr ⟨K, hkT, Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨hy, hv⟩, rfl⟩)⟩
      · exact Finset.mem_biUnion.mpr ⟨L, hl, Finset.mem_union_right _ hz⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin] at hc
    · have he : M.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
      rw [← he]
      exact (hd M hm).trans hc
    · simp [Finset.disjoint_left]
  obtain ⟨g, hg, ht⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp h
  let W := U.attach.filter fun K ↦ (g K).isLeft
  let B := W.image Subtype.val
  have hb : B ⊆ U := by
    intro K hk
    obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hk
    exact K.property
  let i : B → U := fun K ↦ ⟨K.val, hb K.property⟩
  have hex : ∀ K : B, ∃ a ∈ Y, g (i K) = Sum.inl a ∧ ∃ v ∈ K.val, G.Adj v a := by
    intro K
    have hi : i K ∈ W := by
      obtain ⟨L, hl, he⟩ := Finset.mem_image.mp K.property
      exact (show L = i K from Subtype.ext he) ▸ hl
    have hleft := (Finset.mem_filter.mp hi).2
    rcases Finset.mem_union.mp (ht (i K)) with ha | ha
    · obtain ⟨a, hy, he⟩ := Finset.mem_map.mp ha
      exact ⟨a, (Finset.mem_filter.mp hy).1, he.symm, (Finset.mem_filter.mp hy).2⟩
    · obtain ⟨a, _, he⟩ := Finset.mem_map.mp ha
      rw [← he] at hleft
      contradiction
  choose φ hy he ha using hex
  refine ⟨B, hb, φ, fun K L hkl ↦ Subtype.ext (congrArg (fun x : U ↦ x.val)
    (show i K = i L from hg ((he K).trans (by rw [hkl, he])))), hy, ha, ?_⟩
  have hsub : (U.attach \ W).image g ⊆ (Finset.univ : Finset (Fin d)).map .inr := by
    intro a ha
    obtain ⟨K, hk, rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_union.mp (ht K) with h | h
    · obtain ⟨a, _, he⟩ := Finset.mem_map.mp h
      exact ((Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _, by rw [← he]; rfl⟩)).elim
    exact h
  have hn := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_attach] at hn
  have : B.card = W.card := Finset.card_image_of_injective _ Subtype.val_injective
  change U.card - W.card ≤ d at hn
  omega

end Papers.arxiv_2606_16921
