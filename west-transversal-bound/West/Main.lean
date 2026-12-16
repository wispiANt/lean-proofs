module

public import West.Accounting
public import West.Construct
public import West.Dual
public import West.Last
public import West.Partial
public import West.Refined
public import West.Stall

/-! # West's transversal conjecture (Henning–Yeo, Conjecture 12) -/

public section
open Papers.arxiv_2606_16921 Papers.arxiv_2606_16921.Hypergraph
open scoped Hypergraph

namespace West

/-- A cheap exact cover on a factor-critical shadow saves one half-edge.
The positive size of A is established by the ordered-history argument in
`weighted_local_of_step` before we seek a crossing. -/
theorem weighted_local.{u} : WeightedLocal.{u} := by
  classical
  apply weighted_local_of_step
  · intro V _ H hmin f hf hp x _ G hge hle hnfc
    exact west_deficiency_one hmin hf hp hge hle hnfc
  intro V _ H hmin f hf hp x hx G hge hle _ hd ha
  have hmax : G.maxMatchedOn Finset.univ + 1 = (Finset.univ : Finset V).card := by
    have := (G.gallai_edmonds_structure Finset.univ).2
    omega
  have hhigh : ∀ K ∈ G.gallaiEdmondsComps Finset.univ, westIsHighComp H f K := by
    intro K hk
    obtain ⟨v, hv⟩ := Finset.card_pos.mp ha
    have hvK : v ∉ K := fun hm ↦
      Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
        (((G.gallaiEdmondsComps_props Finset.univ).1 K hk).2.1 hm) hv
    have hlt : K.card < Nat.card V := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      exact Finset.card_lt_card ⟨Finset.subset_univ _, fun h ↦ hvK (h (Finset.mem_univ v))⟩
    exact west_expensive hmin hf hle hmax hk hlt (B := ∅) (by simp) (by simp)
      (by simp [Nat.card_eq_fintype_card])
  by_contra hn
  have hstall : ∀ K ∈ G.gallaiEdmondsComps Finset.univ, 3 ≤ K.card → x ∉ K →
      ∀ u ∈ K, ∀ w, {u,w} ∈ E(H) → w ∉ K → G.Adj u w := by
    intro K hk h3 hnx u hu w he hw
    by_contra h
    exact hn ⟨u, w, he, h, K, hk, h3, hnx, Or.inl ⟨hu, hw⟩⟩
  obtain ⟨y,z,a,b,hyz,hxy,hxz,hy,hz,hab,hA,hb⟩ :=
    west_stall hmin hf hp hx hge hd ha hhigh hstall
  exact west_last hmin hf hp hx hge hle hd hyz hxy hxz hy hz hab hA hb
    (west_refined hmin hf hp)

variable {V : Type*} [Finite V] {H : Hypergraph V} {f : Set V → ℝ}

/-- Twice the cover number is at most the order plus the singleton weight
plus two thirds of the pair weight. -/
theorem weighted_cover (hs : IsSpanning H) (hc : IsEdgeCovering H)
    (hr : HasMaxRankLe H 3) (hf : IsExactFracEdgeCover H f) :
    2 * (edgeCoverNum H : ℝ) ≤ (Nat.card V : ℝ) + penalty H f :=
  weighted_of_local weighted_local hr hs hc hf

theorem additive_cover (hs : IsSpanning H) (hc : IsEdgeCovering H)
    (hr : HasMaxRankLe H 3) (hf : IsExactFracEdgeCover H f) :
    (edgeCoverNum H : ℝ) ≤ fracWeight H f + (Nat.card V : ℝ) / 6 :=
  additive_of_weighted hr hs hf (weighted_cover hs hc hr hf)

/-- Each index is one edge occurrence. Equal edges and isolated vertices are allowed. -/
theorem transversal_bound {I : Type*} [Finite I]
    (edge : I → Finset V) {k : ℕ} (hk : 2 ≤ k) (hu : ∀ i, (edge i).card = k)
    (hd : ∀ v, {i | v ∈ edge i}.ncard ≤ 3) :
    (transversalNum edge : ℝ) ≤ (Nat.card V : ℝ) / k + (Nat.card I : ℝ) / 6 :=
  transversalNum_le_of_cover_bound edge hk hu hd fun _ hs hc hr _ hf ↦
    additive_cover hs hc hr hf

/-- The minimum is attained, including when the index type is empty. -/
theorem exists_transversal {I : Type*} [Finite I]
    (edge : I → Finset V) {k : ℕ} (hk : 2 ≤ k) (hu : ∀ i, (edge i).card = k)
    (hd : ∀ v, {i | v ∈ edge i}.ncard ≤ 3) :
    ∃ T, IsTransversal edge T ∧ T.card = transversalNum edge ∧
      (T.card : ℝ) ≤ (Nat.card V : ℝ) / k + (Nat.card I : ℝ) / 6 := by
  let := Fintype.ofFinite V
  have hall : IsTransversal edge Finset.univ := by
    intro i
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (edge i).card by rw [hu]; omega)
    exact ⟨v, Finset.mem_univ _, hv⟩
  have hn : {n : ℕ | ∃ T, IsTransversal edge T ∧ T.card = n}.Nonempty :=
    ⟨_, _, hall, rfl⟩
  obtain ⟨T, ht, hcard⟩ := Nat.sInf_mem hn
  change T.card = transversalNum edge at hcard
  refine ⟨T, ht, hcard, ?_⟩
  rw [hcard]
  exact transversal_bound edge hk hu hd

end West
