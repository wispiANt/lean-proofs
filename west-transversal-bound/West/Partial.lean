module

public import West.PartialOutside
import West.PartialSep
import West.Block
import West.Classes
import Mathlib.Tactic.Linarith

/-! # Deficiency one for partial shadows of minimal counterexamples -/

public section
namespace Papers.arxiv_2606_16921
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

universe u

/-- Every partial shadow containing the initial graph has deficiency one
when it is not factor-critical. -/
theorem west_deficiency_one {V : Type u} [Fintype V] {H : Hypergraph V}
    (hmin : IsMinimalWestCounterexample H) {f : Set V → ℝ}
    (hf : IsExactFracEdgeCover H f) (hpen : penalty H f < 1)
    {x : V} {G : SimpleGraph V} (hge : initialShadowGraph H x ≤ G)
    (hle : G ≤ shadowGraph H) (hnfc : ¬ G.IsFactorCritical) :
    (G.gallaiEdmondsA Finset.univ).card + 1 = (G.gallaiEdmondsComps Finset.univ).card := by
  classical
  by_contra hne
  have hgap : (G.gallaiEdmondsA Finset.univ).card + 3 ≤
      (G.gallaiEdmondsComps Finset.univ).card := by
    have he := (G.gallai_edmonds_structure Finset.univ).2
    have hm := G.maxMatchedOn_le_card Finset.univ
    obtain ⟨k, hk⟩ := G.even_maxMatchedOn Finset.univ
    obtain ⟨j, hj⟩ := hmin.1.odd_natCard
    rw [Nat.card_eq_fintype_card] at hj
    rw [Finset.card_univ] at he hm
    omega
  let X := westHighComps H f G
  let N := westCompNeighborsA G
  have hh : ∀ T ⊆ X, 3 * T.card < 2 * (N T).card + 9 := by
    intro T ht
    have h := west_count hmin.1.1 hmin.1.2.2.1 hf hge ht
    have hr : 3 * (T.card : ℝ) < 2 * ((westCompNeighborsA G T).card : ℝ) + 9 := by
      linarith only [h, hpen]
    unfold N
    exact_mod_cast hr
  -- A deficiency of at most one would already give a saving on the whole instance.
  have hex : ∃ T ⊆ X, (N T).card + 2 ≤ T.card := by
    by_contra! h
    have hz : westCompNeighborsA G ∅ = ∅ := by
      ext a
      simp [westCompNeighborsA]
    have hc := west_outside hmin hf hle hnfc (S := ∅) (d := 1) (Finset.empty_subset _)
      (fun T ht ↦ by
        have ht' : T.card < (westCompNeighborsA G T).card + 2 := h T ht
        rw [hz, Finset.card_empty]
        omega)
      (by rw [hz, Finset.card_empty]; omega) ∅ (by simp) (by simp [hz])
    simp at hc
  let F := X.powerset.filter fun T ↦ (N T).card + 2 ≤ T.card
  have hF : F.Nonempty := by
    obtain ⟨T, ht, hn⟩ := hex
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht, hn⟩⟩
  obtain ⟨S, hs, hsmall⟩ := Finset.exists_min_image F Finset.card hF
  obtain ⟨hsx, hsn⟩ := Finset.mem_filter.mp hs
  have hS := Finset.mem_powerset.mp hsx
  have h := hh S hS
  have hcard : S.card = (N S).card + 2 := by omega
  have h4 : S.card ≤ 4 := by omega
  have hminS : ∀ T ⊂ S, T.card ≤ (N T).card + 1 := by
    intro T ht
    by_contra! hh
    exact (Finset.card_lt_card ht).not_ge (hsmall T (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (ht.1.trans hS), by omega⟩))
  -- The tight family absorbs two units of deficiency, leaving a saving outside it.
  have hw := west_outside hmin hf hle hnfc hS (d := 0)
    (fun T ht ↦ by
      change T.card + (N S).card ≤ (N T).card + S.card + 0
      have := hh T ht
      omega)
    (by unfold N at hcard; omega)
  exact hpen.not_ge (west_classes hmin.1.1 hmin.1.2.2.1 hf hge hS hcard h4 hminS
    (west_sep hmin hf hle hS hcard hw)
    (fun hs4 ↦ west_block hmin hf hle hS hcard hs4 hw))

end Papers.arxiv_2606_16921
