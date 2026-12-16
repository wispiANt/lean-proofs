module

public import Papers.arxiv_2606_16921.Defs

/-! # The transversal bound from exact fractional covers of rank at most three

The dual has one vertex per edge index. Original vertices with identical incidence
sets give a single dual edge, whose weight records their multiplicity.
-/

@[expose] public section

namespace West

open Papers.arxiv_2606_16921.Hypergraph

variable {I V : Type*}

/-- A set of vertices meeting every indexed edge. -/
def IsTransversal (edge : I → Finset V) (T : Finset V) : Prop :=
  ∀ i, ∃ v ∈ T, v ∈ edge i

/-- Minimum size of a transversal, with value zero if none exists. -/
noncomputable def transversalNum (edge : I → Finset V) : ℕ :=
  sInf {n : ℕ | ∃ T : Finset V, IsTransversal edge T ∧ T.card = n}

/-- Incidence dual, retaining repeated original edges as separate vertices. -/
def dual (edge : I → Finset V) : Hypergraph I where
  vertexSet := Set.univ
  edgeSet := Set.range fun v => {i | v ∈ edge i}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

/-- Choose one representative of each incidence set in a minimum dual cover. -/
theorem transversalNum_le_dual [Finite I] (edge : I → Finset V)
    (hc : IsEdgeCovering (dual edge)) :
    transversalNum edge ≤ edgeCoverNum (dual edge) := by
  classical
  obtain ⟨C, hC, hcard⟩ := exists_isEdgeCover_card_eq_edgeCoverNum hc
  have hrep (e : ↥C) : ∃ v : V, {i | v ∈ edge i} = e.val := hC.1 e.property
  choose rep hrep_eq using hrep
  let T := C.attach.image rep
  have ht : IsTransversal edge T := by
    intro i
    obtain ⟨e, he, hi⟩ := hC.2 (show i ∈ (dual edge).vertexSet from Set.mem_univ _)
    let x : ↥C := ⟨e, he⟩
    refine ⟨rep x, Finset.mem_image_of_mem rep (Finset.mem_attach _ x), ?_⟩
    change i ∈ {j | rep x ∈ edge j}
    rw [hrep_eq]
    exact hi
  calc
    transversalNum edge ≤ T.card := Nat.sInf_le ⟨T, ht, rfl⟩
    _ ≤ C.attach.card := Finset.card_image_le
    _ = edgeCoverNum (dual edge) := Finset.card_attach.trans hcard

/-- Aggregate weights of vertices with the same incidence set.
Uniformity gives exact unit coverage at every dual vertex. -/
theorem dual_exact_cover [Finite I] [Finite V]
    (edge : I → Finset V) {k : ℕ} (hk : 2 ≤ k) (hu : ∀ i, (edge i).card = k)
    (hd : ∀ v, {i | v ∈ edge i}.ncard ≤ 3) :
    IsEdgeCovering (dual edge) ∧ HasMaxRankLe (dual edge) 3 ∧
      ∃ f, IsExactFracEdgeCover (dual edge) f ∧
        fracWeight (dual edge) f = (Nat.card V : ℝ) / k := by
  classical
  let := Fintype.ofFinite V
  let H := dual edge
  let inc : V → Set I := fun v => {i | v ∈ edge i}
  have hm (v : V) : inc v ∈ edgeFinset H := mem_edgeFinset.mpr ⟨v, rfl⟩
  have hc : IsEdgeCovering H := by
    intro i _
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (edge i).card by rw [hu]; omega)
    exact ⟨inc v, mem_edgeFinset.mp (hm v), hv⟩
  have hr : HasMaxRankLe H 3 := by
    rintro e ⟨v, rfl⟩
    exact ⟨Set.toFinite _, hd v⟩
  let f : Set I → ℝ := fun e => ((Finset.univ.filter fun v => inc v = e).card : ℝ) / k
  have hsum (S : Finset (Set I)) :
      ∑ e ∈ S, f e = ((Finset.univ.filter fun v => inc v ∈ S).card : ℝ) / k := by
    simp only [f, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum,
      Finset.sum_card_fiberwise_eq_card_filter]
  have hf : IsExactFracEdgeCover H f := by
    refine ⟨fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    intro i _
    have hfilter :
        (Finset.univ.filter fun v => inc v ∈ (edgeFinset H).filter (fun e => i ∈ e)) =
          edge i := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, hm, true_and]
      rfl
    rw [vertexCoverWeight_def, hsum, hfilter, hu, div_self]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hw : fracWeight H f = (Nat.card V : ℝ) / k := by
    rw [fracWeight_def, hsum]
    simp [hm, Nat.card_eq_fintype_card]
  exact ⟨hc, hr, f, hf, hw⟩

/-- West's bound for uniform indexed hypergraphs of maximum degree three,
given the additive bound for exact fractional covers on their duals. -/
theorem transversalNum_le_of_cover_bound [Finite I] [Finite V]
    (edge : I → Finset V) {k : ℕ} (hk : 2 ≤ k) (hu : ∀ i, (edge i).card = k)
    (hd : ∀ v, {i | v ∈ edge i}.ncard ≤ 3)
    (bound : ∀ H : Hypergraph I, IsSpanning H → IsEdgeCovering H → HasMaxRankLe H 3 →
      ∀ f, IsExactFracEdgeCover H f →
        (edgeCoverNum H : ℝ) ≤ fracWeight H f + (Nat.card I : ℝ) / 6) :
    (transversalNum edge : ℝ) ≤ (Nat.card V : ℝ) / k + (Nat.card I : ℝ) / 6 := by
  obtain ⟨hc, hr, f, hf, hw⟩ := dual_exact_cover edge hk hu hd
  have hb := bound (dual edge) rfl hc hr f hf
  rw [hw] at hb
  exact (Nat.cast_le.mpr (transversalNum_le_dual edge hc)).trans hb

end West
