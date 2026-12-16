module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

/- Uses Google DeepMind’s Berger–Holzman development (Apache 2.0).
Admissible additions are transferred to that side, with a distinguished point chosen there. -/

public import West.RepairGE
public import West.Sequence
public import West.Minimal

public section

namespace Papers.arxiv_2606_16921.Repair

open scoped Finset _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open _root_.SimpleGraph (matchedOn matchedOn_def unmatchedOn_def matchedOn_add_unmatchedOn)

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {T : Finset V}
variable {H : Hypergraph V} {x : V} {G' : SimpleGraph V}

omit [Fintype V] in
lemma trace_pair (a b : (T : Set V)) (h : {a.val, b.val} ∈ E(H)) :
    {a,b} ∈ E(traceSubtype H (T : Set V)) := by
  refine mem_traceSubtype_edgeSet_iff.mpr ⟨⟨a, by simp⟩, _, h, ?_⟩
  ext c
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage, Subtype.ext_iff]

lemma step_mono (h : Step H x G G') : G ≤ G' := by
  obtain ⟨-, _, _, -, -, rfl, -⟩ := h
  exact le_sup_left

lemma transfer_step (h : Step H x G G') (hs : Stay G' T)
    (hodd : Odd (Fintype.card V)) (ht : Odd T.card)
    (hd : G.gallaiEdmondsD Finset.univ ⊆ T) {y : (T : Set V)}
    (hy : y.val = x ∨ y.val ∉ G.gallaiEdmondsD Finset.univ) :
    Step (traceSubtype H (T : Set V)) y (G.induce (T : Set V)) (G'.induce (T : Set V)) := by
  classical
  have hs' : Stay G T := fun _ _ hu huv ↦ hs hu (step_mono h huv)
  obtain ⟨⟨ho, ha⟩, u, w, he, hn, rfl, K, hk, hc, hx, hc'⟩ := h
  have hkd := ((G.gallaiEdmondsComps_props _).1 K hk).2.1
  have huw : u ≠ w := by
    rintro rfl
    tauto
  have hadj : (G ⊔ SimpleGraph.fromEdgeSet {s(u, w)}).Adj u w := by
    apply Or.inr; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨rfl, huw⟩
  have huwt : u ∈ T ∧ w ∈ T := by
    rcases hc' with ⟨hu, -⟩ | ⟨hw, -⟩
    · exact ⟨hd (hkd hu), hs (hd (hkd hu)) hadj⟩
    · exact ⟨hs (hd (hkd hw)) hadj.symm, hd (hkd hw)⟩
  let a : (T : Set V) := ⟨u, huwt.1⟩
  let b : (T : Set V) := ⟨w, huwt.2⟩
  obtain ⟨ho', ha', L, hl, hcl, hl'⟩ := transfer hs' ho hodd ht hd hk ha
  refine ⟨⟨ho', ha'⟩, a, b, trace_pair a b he, hn, ?_, L, hl, hcl.symm ▸ hc, ?_, ?_⟩
  · ext i j
    change (G.Adj i.val j.val ∨ (SimpleGraph.fromEdgeSet {s(u,w)}).Adj i.val j.val) ↔
      (G.Adj i.val j.val ∨ (SimpleGraph.fromEdgeSet {s(a,b)}).Adj i j)
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      ne_eq, Subtype.ext_iff, a, b]
  · rw [hl']
    rcases hy with h | h
    · rwa [h]
    · exact fun h' ↦ h (hkd h')
  · rw [hl', hl']
    exact hc'


omit [Fintype V] in
lemma initial_le (hs : Stay (initialShadowGraph H x) T) (y : (T : Set V))
    (hy : x ∈ T → y.val = x) :
    (initialShadowGraph H x).induce (T : Set V) ≤
      initialShadowGraph (traceSubtype H (T : Set V)) y := by
  intro a b hab
  obtain ⟨hne, h | h⟩ := initialShadowGraph_adj_iff.mp
    (show (initialShadowGraph H x).Adj a.val b.val from hab)
  · refine initialShadowGraph_adj_iff.mpr ⟨fun e ↦ hne (congrArg Subtype.val e),
      Or.inl ⟨trace_pair a b h.1, ?_⟩⟩
    rcases h.2 with ha | hb
    · exact Or.inl (Subtype.ext (ha.trans (hy (ha ▸ a.property)).symm))
    · exact Or.inr (Subtype.ext (hb.trans (hy (hb ▸ b.property)).symm))
  · obtain ⟨-, e, he, hc, ha, hb⟩ := mk_mem_threeShadow_iff.mp h
    have hsub : e ⊆ Set.range (Subtype.val : ↑(T : Set V) → V) := by
      intro c hce
      have ht : c ∈ T := by
        by_cases hh : a.val = c
        · exact hh ▸ a.property
        exact hs a.property (initialShadowGraph_adj_of_mem_threeShadow
          (mk_mem_threeShadow_iff.mpr ⟨hh, e, he, hc, ha, hce⟩))
      exact ⟨⟨c, ht⟩, rfl⟩
    exact initialShadowGraph_adj_of_mem_threeShadow (mk_mem_threeShadow_iff.mpr
      ⟨fun e ↦ hne (congrArg Subtype.val e), Subtype.val ⁻¹' e,
        mem_traceSubtype_edgeSet_iff.mpr ⟨⟨a, ha⟩, e, he, rfl⟩,
        (Set.ncard_preimage_of_injective_subset_range Subtype.val_injective hsub).trans hc, ha, hb⟩)

omit [Fintype V] in
lemma initial_three [Finite V] (hr : HasMaxRankLe H 3) (x : V) (T : Finset V) :
    threeShadow (traceSubtype H (T : Set V)) ⊆
      ((initialShadowGraph H x).induce (T : Set V)).edgeSet := by
  rintro _ ⟨a,b,rfl,hne,e,he,hc,ha,hb⟩
  obtain ⟨-, d, hd, rfl⟩ := mem_traceSubtype_edgeSet_iff.mp he
  have hle := Set.ncard_le_ncard (Set.image_preimage_subset Subtype.val d :
    (Subtype.val : ↑(T : Set V) → V) '' (Subtype.val ⁻¹' d) ⊆ d)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, hc] at hle
  exact initialShadowGraph_adj_of_mem_threeShadow (mk_mem_threeShadow_iff.mpr
    ⟨fun h ↦ hne (Subtype.ext h), d, hd, le_antisymm (hr d hd).2 hle, ha, hb⟩)

lemma saving_cut (hr : HasMaxRankLe H 3) (hrch : Reach H x G)
    (hs : Stay G T) (hodd : Odd (Fintype.card V)) (ht : Odd T.card)
    (hd : G.gallaiEdmondsD Finset.univ ⊆ T) (hcard : 1 < T.card)
    (hfc : (G.induce (T : Set V)).IsFactorCritical) :
    edgeCoverNum (traceSubtype H (T : Set V)) ≤ (T.card - 1) / 2 := by
  classical
  obtain ⟨n,g,h0,rfl,hg⟩ := hrch.exists_sequence
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : g i ≤ g j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact le_trans (ih (by omega)) (step_mono (hg j (by omega)))
  have hdi (i : ℕ) (hi : i < n) : (g i).gallaiEdmondsD Finset.univ ⊆ T :=
    (D_mono (hmono i n hi.le le_rfl) (hg i hi).1.1 hodd).trans hd
  have hsi (i : ℕ) (hi : i ≤ n) : Stay (g i) T :=
    fun _ _ hu huv ↦ hs hu (hmono i n hi le_rfl huv)
  have hy : ∃ y : (T : Set V), (x ∈ T → y.val = x) ∧
      ∀ i < n, y.val = x ∨ y.val ∉ (g i).gallaiEdmondsD Finset.univ := by
    by_cases hx : x ∈ T
    · exact ⟨⟨x, hx⟩, fun _ ↦ rfl, fun _ _ ↦ Or.inl rfl⟩
    by_cases hn : n = 0
    · obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      exact ⟨⟨a,ha⟩, fun h ↦ (hx h).elim, fun i hi ↦ by omega⟩
    have hlt : n - 1 < n := by omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (hg _ hlt).1.2
    obtain ⟨-, hna, b, hb, hab⟩ := _root_.SimpleGraph.mem_gallaiEdmondsA.mp ha
    refine ⟨⟨a, hsi _ hlt.le (hdi _ hlt hb) hab⟩, fun h ↦ (hx h).elim, fun i hi ↦ Or.inr ?_⟩
    exact fun h ↦ hna (D_mono (hmono i (n-1) (by omega) hlt.le) (hg i hi).1.1 hodd h)
  obtain ⟨y, hy, hy'⟩ := hy
  have hc : Nat.card (T : Set V) = T.card := by simp
  rw [← hc]
  refine saving_of_subsequence (by omega) y (n+1)
    (fun i ↦ (g i.val).induce (T : Set V)) (by omega) ?_ ?_ hfc ?_
  · change (g 0).induce _ ≤ _
    rw [h0]
    exact initial_le (h0 ▸ hsi 0 (Nat.zero_le _)) y hy
  · change _ ⊆ ((g 0).induce _).edgeSet
    rw [h0]
    exact initial_three hr x T
  · intro i hi
    exact transfer_step (hg i (by omega)) (hsi _ (by omega)) hodd ht
      (hdi i (by omega)) (hy' i (by omega))

end Papers.arxiv_2606_16921.Repair
