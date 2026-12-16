module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


/- The matching restriction in closed_cut is adapted from Google DeepMind's
MinimalCounterexample.lean (Apache License 2.0). -/
public import West.StallEdge

public section
namespace Papers.arxiv_2606_16921.Stall
open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open _root_.SimpleGraph (matchedOn matchedOn_def even_matchedOn)
variable {V : Type*} [Fintype V] {H : Hypergraph V} {x : V} {G : SimpleGraph V}
  {K : Finset V} {f : Set V → ℝ}

lemma closed_cut (P : Partial H x G) (hfcH : (shadowGraph H).IsFactorCritical)
    (hA : 1 ≤ (cut G).card) (hKcomp : K ∈ Comps G) (hl : K.card ≠ 1) (hx : x ∉ K) :
    2 ≤ (cut G).card := by
  classical
  by_contra! h
  obtain ⟨u₀,hu⟩ := Finset.card_eq_one.mp (show (cut G).card = 1 by omega)
  have hu₀NotK : u₀ ∉ K := fun hk ↦ not_cut hKcomp hk (by simp [hu])
  obtain ⟨m, hm, hm_card⟩ :=
    (isFactorCritical_iff_forall_exists_isMatchOn (shadowGraph H)).mp hfcH u₀
  have hm_all : ∀ v, v ≠ u₀ → ∃ w, w ≠ u₀ ∧ m v = some w := by
    have hsub : (Finset.univ.erase u₀).filter (fun z ↦ (m z).isSome) = Finset.univ.erase u₀ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [← matchedOn_def, hm_card, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ])
    intro v hvu
    have hv' : v ∈ (Finset.univ.erase u₀).filter (fun z ↦ (m z).isSome) :=
      hsub.symm ▸ Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
    obtain ⟨w, hvw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv').2
    exact ⟨w, (Finset.mem_erase.mp (hm.1 v w hvw).2.1).1, hvw⟩
  let mK : V → Option V := fun z ↦ if z ∈ K then m z else none
  have hstay : ∀ z ∈ K, ∃ w ∈ K, m z = some w := by
    intro z hz
    obtain ⟨w, hwu, hzw⟩ := hm_all z (fun h ↦ hu₀NotK (h ▸ hz))
    by_cases hwK : w ∈ K
    · exact ⟨w, hwK, hzw⟩
    · have hadj := (hm.1 z w hzw).2.2
      obtain ⟨_,e,he,hzE,hwE⟩ := (shadowGraph_adj_iff_exists_mem P.rank).mp hadj
      have hwA := (confined P he hKcomp ⟨z,hzE,hz⟩
        (Or.inr (Or.inr ⟨hl,hx⟩)) ⟨hwE,hwK⟩).2
      exact (hwu (by simpa only [Finset.mem_coe,hu,Finset.mem_singleton] using hwA)).elim
  have hmK_match : (shadowGraph H).IsMatchOn K mK := by
    refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩ <;>
      (by_cases ha : a ∈ K; swap; · simp only [mK, ha, ↓reduceIte] at hab; cases hab)
    · simp only [mK, ha, ↓reduceIte] at hab
      obtain ⟨b', hb'K, hab'⟩ := hstay a ha
      have hbb : b = b' := Option.some.inj (hab.symm.trans hab')
      exact ⟨ha, hbb ▸ hb'K, (hm.1 a b hab).2.2⟩
    · simp only [mK, ha, ↓reduceIte] at hab
      obtain ⟨b', hb'K, hab'⟩ := hstay a ha
      have hbb : b = b' := Option.some.inj (hab.symm.trans hab')
      simp only [mK, hbb ▸ hb'K, ↓reduceIte]
      exact hm.2 a b hab
  have hmK_card : matchedOn K mK = K.card := by
    rw [matchedOn_def]; congr 1; ext z
    simp only [Finset.mem_filter, mK, and_iff_left_iff_imp]
    intro hz; obtain ⟨w, _, hzw⟩ := hstay z hz; simp [hz, hzw]
  obtain ⟨p, hp⟩ := hmK_card ▸ even_matchedOn hmK_match
  obtain ⟨q, hq⟩ := (G.gallai_edmonds_structure Finset.univ).1 K hKcomp
  omega
end Papers.arxiv_2606_16921.Stall
