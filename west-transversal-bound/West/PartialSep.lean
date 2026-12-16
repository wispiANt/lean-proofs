module

public import West.Block

/-! # Simultaneously exposed components cannot touch -/

public section
namespace Papers.arxiv_2606_16921
open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

theorem west_sep {V : Type*} [Fintype V] [DecidableEq V] {H : Hypergraph V}
    (_hmin : IsMinimalWestCounterexample H)
    {f : Set V → ℝ} (_hf : IsExactFracEdgeCover H f)
    {G : SimpleGraph V} (hG_le : G ≤ shadowGraph H)
    {S : Finset (Finset V)} (hS : S ⊆ westHighComps H f G)
    (_hcard : S.card = (westCompNeighborsA G S).card + 2)
    (hW : ∀ C : Finset (Set V), (C : Set (Set V)) ⊆ E(H) →
      (↑(S.biUnion id ∪ westCompNeighborsA G S) : Set V) ⊆ ⋃₀ (C : Set (Set V)) →
      (S.biUnion id ∪ westCompNeighborsA G S).card < 2 * C.card) :
    ∀ K ∈ S, ∀ L ∈ S, K ≠ L → ∀ φ : (westCompNeighborsA G S) ≃ ((S.erase K).erase L),
      (∀ a, ∃ v ∈ (φ a).1, G.Adj v a.1) →
        ∀ v ∈ K, ∀ w ∈ L, ¬ (shadowGraph H).Adj v w := by
  classical
  intro K hK L hL hne φ hφ v hv w hw hadj
  have hcomp : S ⊆ G.gallaiEdmondsComps Finset.univ := fun _ h ↦ (Finset.mem_filter.mp (hS h)).1
  obtain ⟨_, e, he, _, hve, hwe⟩ := shadowGraph_adj_iff.mp hadj
  obtain ⟨C, hC, hc, hcsize⟩ := west_component_cover hG_le (hcomp hK) hv he hve
  obtain ⟨D, hD, hd, hdsize⟩ := west_erase_cover hG_le (hcomp hL) hw
  let U := (S.erase K).erase L
  let A := westCompNeighborsA G S
  have hall : ∀ a : A, ∃ F : Finset (Set V), (F : Set (Set V)) ⊆ E(H) ∧
      (↑(φ a).1 : Set V) ∪ {a.1} ⊆ ⋃₀ (F : Set (Set V)) ∧ 2 * F.card ≤ (φ a).1.card + 1 := by
    intro a
    obtain ⟨x, hx, hxa⟩ := hφ a
    obtain ⟨_, d, hde, _, hxd, had⟩ := shadowGraph_adj_iff.mp (hG_le hxa)
    have hm := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (φ a).2)
    obtain ⟨F, hF, hcov, hsize⟩ := west_component_cover hG_le (hcomp hm) hx hde hxd
    exact ⟨F, hF, (Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr had)).trans hcov,
      hsize⟩
  choose F hF hcov hsize using hall
  let P := Finset.univ.biUnion F
  have hp : (P : Set (Set V)) ⊆ E(H) := by
    intro d h
    obtain ⟨a, _, hda⟩ := Finset.mem_biUnion.mp h
    exact hF a hda
  have hhit : ∀ a : A, (↑(φ a).1 : Set V) ∪ {a.1} ⊆ ⋃₀ (P : Set (Set V)) := by
    intro a z hz
    obtain ⟨d, hda, hzd⟩ := hcov a hz
    exact ⟨d, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hda⟩, hzd⟩
  have hb := hW (C ∪ D ∪ P) (by
    simp only [Finset.coe_union]
    exact Set.union_subset (Set.union_subset hC hD) hp) (by
    rw [Finset.coe_union (C ∪ D) P, Finset.coe_union C D, Set.sUnion_union, Set.sUnion_union]
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨B, hB, hzB⟩ := Finset.mem_biUnion.mp h
      by_cases hk : B = K
      · subst B; exact Or.inl (Or.inl (hc (Or.inl hzB)))
      by_cases hl : B = L
      · subst B
        by_cases hzw : z = w
        · subst z; exact Or.inl (Or.inl (hc (Or.inr hwe)))
        exact Or.inl (Or.inr (hd (Finset.mem_erase.mpr ⟨hzw, hzB⟩)))
      let b : U := ⟨B, Finset.mem_erase.mpr ⟨hl, Finset.mem_erase.mpr ⟨hk, hB⟩⟩⟩
      apply Or.inr
      apply hhit (φ.symm b)
      rw [φ.apply_symm_apply]
      exact Or.inl hzB
    · exact Or.inr (hhit ⟨z, h⟩ (Or.inr rfl)))
  have hps : 2 * P.card ≤ (∑ B ∈ U, B.card) + A.card := by
    have h1 : P.card ≤ ∑ a : A, (F a).card := Finset.card_biUnion_le
    have h2 : 2 * ∑ a : A, (F a).card ≤ ∑ a : A, ((φ a).1.card + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ ↦ hsize a
    have h3 : (∑ a : A, (φ a).1.card) = ∑ B ∈ U, B.card := by
      rw [Equiv.sum_comp φ (fun B : U ↦ B.1.card), Finset.sum_coe_sort]
    rw [Finset.sum_add_distrib, h3, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, mul_one] at h2
    omega
  rw [west_block_card S hcomp] at hb
  have hsum : (∑ B ∈ U, B.card) + L.card + K.card = ∑ B ∈ S, B.card := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm, hL⟩),
        Finset.sum_erase_add _ _ hK]
  have := Finset.card_union_le C D
  have := Finset.card_union_le (C ∪ D) P
  dsimp only [A] at hps
  omega

end Papers.arxiv_2606_16921
