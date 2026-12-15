module

public import Mathlib
public import ErdosRothschild.Defs

@[expose] public section

/-!
# Valid two-colourings of a host graph, isomorphism invariance, the maximum over `Fin n`

Colour `0` is red, colour `1` is blue. A colouring labels the actual edges of `G` only
(`SimpleGraph.EdgeLabeling`, a function on `G.edgeSet`); nonedges carry no choice.
`F k G` counts colourings with no red `K_(k+1)` and no blue `K_k` (Pikhurko–Staden, FMS 2024,
`F(G; k+1, k)`).
-/

namespace ErdosRothschild

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

/-! ## Transport along an isomorphism -/

/-- Transport an edge labelling along a graph isomorphism. -/
def transport {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (K : Type*) :
    G.EdgeLabeling K ≃ G'.EdgeLabeling K :=
  Equiv.arrowCongr e.mapEdgeSet (Equiv.refl K)

theorem lab_congr {G : SimpleGraph V} {K : Type*} (χ : G.EdgeLabeling K) {x y x' y' : V}
    (hx : x = x') (hy : y = y') (h : G.Adj x y) (h' : G.Adj x' y') :
    χ ⟨s(x, y), h⟩ = χ ⟨s(x', y'), h'⟩ := by
  subst hx; subst hy; rfl

theorem transport_mk {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') {K : Type*}
    (χ : G.EdgeLabeling K) (x y : W) (h : G'.Adj x y) :
    transport e K χ ⟨s(x, y), h⟩ = χ ⟨s(e.symm x, e.symm y), e.symm.map_adj_iff.mpr h⟩ :=
  rfl

/-- The colour-`c` graph of `χ` is isomorphic (by `e` itself) to that of the transported labelling. -/
def labelIso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') {K : Type*}
    (χ : G.EdgeLabeling K) (c : K) :
    χ.labelGraph c ≃g (transport e K χ).labelGraph c where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    change ((transport e K χ).labelGraph c).Adj (e a) (e b) ↔ (χ.labelGraph c).Adj a b
    simp only [EdgeLabeling.labelGraph_adj]
    constructor
    · rintro ⟨H, hH⟩
      refine ⟨e.map_adj_iff.mp H, ?_⟩
      rw [transport_mk] at hH
      exact (lab_congr χ (e.symm_apply_apply a) (e.symm_apply_apply b) _ _).symm.trans hH
    · rintro ⟨H, hH⟩
      refine ⟨e.map_adj_iff.mpr H, ?_⟩
      rw [transport_mk]
      exact (lab_congr χ (e.symm_apply_apply a) (e.symm_apply_apply b) _ _).trans hH

theorem valid_transport {k : ℕ} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (χ : G.EdgeLabeling (Fin 2)) : Valid k (transport e (Fin 2) χ) ↔ Valid k χ := by
  unfold Valid
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0.comap (labelIso e χ 0).isContained, h1.comap (labelIso e χ 1).isContained⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0.comap (labelIso e χ 0).isContained', h1.comap (labelIso e χ 1).isContained'⟩

/-- The valid colourings of isomorphic hosts correspond bijectively. -/
def validEquiv (k : ℕ) {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    {χ : G.EdgeLabeling (Fin 2) // Valid k χ} ≃ {χ : G'.EdgeLabeling (Fin 2) // Valid k χ} :=
  (transport e (Fin 2)).subtypeEquiv fun χ => (valid_transport e χ).symm

/-- **Isomorphism invariance** of the count (vertex types may differ, e.g. a subtype and `Fin m`). -/
theorem F_iso (k : ℕ) {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') : F k G = F k G' :=
  Nat.card_congr (validEquiv k e)

/-! ## The maximum over all graphs on `Fin n` -/

theorem Fmax_attained (k n : ℕ) : ∃ G : SimpleGraph (Fin n), F k G = Fmax k n := by
  obtain ⟨G, -, hG⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (SimpleGraph (Fin n)))
    Finset.univ_nonempty (fun G => F k G)
  exact ⟨G, hG.symm⟩

theorem F_le_Fmax_fin (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : F k G ≤ Fmax k n :=
  Finset.le_sup (f := fun G : SimpleGraph (Fin n) => F k G) (Finset.mem_univ G)

/-- Any host on any `n`-vertex type is bounded by the maximum. -/
theorem F_le_Fmax (k : ℕ) {n : ℕ} [Fintype V] (hV : Fintype.card V = n) (G : SimpleGraph V) :
    F k G ≤ Fmax k n := by
  let σ : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr hV)
  rw [F_iso k (SimpleGraph.Iso.map σ G)]
  exact F_le_Fmax_fin k _

/-- Extremality is invariant under isomorphism of hosts on `Fin n`. -/
theorem extremal_iso (k : ℕ) {n : ℕ} {G G' : SimpleGraph (Fin n)} (e : G ≃g G') :
    F k G = Fmax k n ↔ F k G' = Fmax k n := by
  rw [F_iso k e]

/-! ## Small exact counts -/

/-- When `|V| < k` every colouring is valid, so `F = 2 ^ e(G)`. -/
theorem F_eq_pow_of_card_lt (k : ℕ) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hk : Fintype.card V < k) :
    F k G = 2 ^ G.edgeFinset.card := by
  have hall : ∀ χ : G.EdgeLabeling (Fin 2), Valid k χ := fun χ =>
    ⟨cliqueFree_of_card_lt (by omega), cliqueFree_of_card_lt hk⟩
  unfold F
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card]
  change Fintype.card (G.edgeSet → Fin 2) = _
  rw [Fintype.card_fun, Fintype.card_fin, edgeFinset_card]

/-- The empty host has exactly one (empty) colouring, and it is valid for `k ≥ 2`. -/
theorem F_bot (k : ℕ) (hk : 2 ≤ k) : F k (⊥ : SimpleGraph V) = 1 := by
  have hall : ∀ χ : (⊥ : SimpleGraph V).EdgeLabeling (Fin 2), Valid k χ := fun χ =>
    ⟨(cliqueFree_bot (by omega)).anti (EdgeLabeling.labelGraph_le χ),
     (cliqueFree_bot hk).anti (EdgeLabeling.labelGraph_le χ)⟩
  haveI : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun ⟨e, he⟩ => by simp at he⟩
  unfold F
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
  haveI : Unique ((⊥ : SimpleGraph V).EdgeLabeling (Fin 2)) :=
    inferInstanceAs (Unique ((⊥ : SimpleGraph V).edgeSet → Fin 2))
  exact Nat.card_unique

/-- The all-blue colouring of the triangle. -/
def allBlue : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 2) := fun _ => 1

/-- On the triangle, a colouring is valid at `k = 3` iff it is not all blue (all red is fine). -/
theorem valid_triangle (χ : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 2)) :
    Valid 3 χ ↔ ¬ χ = allBlue := by
  unfold Valid
  have hred : (χ.labelGraph 0).CliqueFree (3 + 1) := cliqueFree_of_card_lt (by simp)
  simp only [hred, true_and]
  constructor
  · rintro h rfl
    apply h Finset.univ
    refine ⟨?_, by simp⟩
    intro x _ y _ hxy
    rw [EdgeLabeling.labelGraph_adj]
    exact ⟨hxy, rfl⟩
  · intro hχ t ht
    have htu : t = Finset.univ := Finset.eq_univ_of_card t (by rw [ht.card_eq]; simp)
    apply hχ
    funext ⟨e, he⟩
    show χ ⟨e, he⟩ = 1
    induction e using Sym2.ind with
    | h x y =>
      have hxy : x ≠ y := he
      have hadj := ht.isClique (by simp [htu] : x ∈ (t : Set (Fin 3)))
        (by simp [htu] : y ∈ (t : Set (Fin 3))) hxy
      rw [EdgeLabeling.labelGraph_adj] at hadj
      obtain ⟨H, hH⟩ := hadj
      exact hH

theorem F_triangle : F 3 (⊤ : SimpleGraph (Fin 3)) = 7 := by
  classical
  unfold F
  rw [Nat.card_congr (Equiv.subtypeEquivRight valid_triangle), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  change Fintype.card ((⊤ : SimpleGraph (Fin 3)).edgeSet → Fin 2) - 1 = 7
  rw [Fintype.card_fun, Fintype.card_fin, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  rfl

end ErdosRothschild
