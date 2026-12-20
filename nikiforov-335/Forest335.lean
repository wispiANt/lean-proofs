module

/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
/-
Adapted from LeanPool/GraphExtremal/Konig.lean at ecd5fd8b78b43b346b83fe5a618d59b64e39a8d3.
Retained Ore's deficiency lemmas. Changed the conclusion and proof of Kőnig's theorem
to index an oriented matching by Fin C.ncard for a cover C.
See NOTICE-LeanPool.txt. Additional results below the matching construction
apply the forest threshold to the cover and analyze its outside neighbors.
-/
public import Foundation
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

@[expose] public section

open SimpleGraph Finset Function Matrix
namespace Trees335
noncomputable section
variable {V : Type} {G : SimpleGraph V}

/-! ### Ore's deficiency argument -/

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
variable (Adj : L → R → Prop) [DecidableRel Adj]

/-- The neighbourhood in `R` of a finset of left vertices. -/
private def nbr (S : Finset L) : Finset R := Finset.univ.filter (fun y => ∃ x ∈ S, Adj x y)

omit [Fintype L] [DecidableEq L] [DecidableEq R] in
private theorem mem_nbr {S : Finset L} {y : R} : y ∈ nbr Adj S ↔ ∃ x ∈ S, Adj x y := by
  simp [nbr]

omit [Fintype L] in
private theorem nbr_union (S T : Finset L) : nbr Adj (S ∪ T) = nbr Adj S ∪ nbr Adj T := by
  ext y
  simp only [mem_nbr, mem_union, or_and_right, exists_or]

/-- The deficiency of a set of left vertices: how much bigger it is than its neighbourhood. -/
private def deficiency (S : Finset L) : ℤ := (S.card : ℤ) - (nbr Adj S).card

/-! ## The two Hall conditions forced by deficiency-maximality -/

omit [Fintype L] [DecidableEq L] [DecidableEq R] in
/-- **Reverse Hall condition on `nbr Adj S`.** If `S` maximises `deficiency Adj`, every subset of
`nbr Adj S` has at least as many back-neighbours in `S`. Otherwise, deleting exactly those
back-neighbours from `S` would strictly increase the deficiency, contradicting maximality. -/
private theorem hall_nbr {S : Finset L}
    (hSmax : ∀ T : Finset L, deficiency Adj T ≤ deficiency Adj S)
    (A : Finset {y : R // y ∈ nbr Adj S}) :
    A.card ≤ (Finset.univ.filter (fun l : {x : L // x ∈ S} => ∃ y ∈ A, Adj l.1 y.1)).card := by
  classical
  rw [univ_eq_attach, filter_attach (fun l ↦ ∃ y ∈ A, Adj l y.1), card_map, card_attach]
  set P := S.filter fun l ↦ ∃ y ∈ A, Adj l y.1
  set A' := A.map (Embedding.subtype _)
  have hPS : P ⊆ S := filter_subset _ _
  have hA : A' ⊆ nbr Adj S := fun y hy ↦ by
    obtain ⟨y, -, rfl⟩ := mem_map.1 hy
    exact y.2
  -- the neighbourhood of `S \ P` misses `A'`
  have hN : nbr Adj (S \ P) ⊆ nbr Adj S \ A' := fun y hy ↦ by
    obtain ⟨x, hx, hxy⟩ := (mem_nbr Adj).1 hy
    obtain ⟨hxS, hxP⟩ := mem_sdiff.1 hx
    refine mem_sdiff.2 ⟨(mem_nbr Adj).2 ⟨x, hxS, hxy⟩, fun hyA ↦ hxP (mem_filter.2 ⟨hxS, ?_⟩)⟩
    obtain ⟨y', hy', rfl⟩ := mem_map.1 hyA
    exact ⟨y', hy', hxy⟩
  have h₁ := card_le_card hN
  have h₂ := hSmax (S \ P)
  have h₃ := card_le_card hA
  rw [card_sdiff_of_subset hA] at h₁
  simp only [deficiency, card_sdiff_of_subset hPS] at h₂
  simp only [A', card_map] at h₁ h₃
  have := card_le_card hPS
  omega

omit [Fintype L] [DecidableEq L] in
/-- **Forward Hall condition on `L \ S`.** If `S` maximises `deficiency Adj`, every subset of
`L \ S` has an image in `R \ nbr Adj S` at least as large. Otherwise, adjoining it to `S` would
strictly increase the deficiency, contradicting maximality. -/
private theorem hall_compl {S : Finset L}
    (hSmax : ∀ T : Finset L, deficiency Adj T ≤ deficiency Adj S)
    (A : Finset {x : L // x ∉ S}) :
    A.card ≤ (Finset.univ.filter
      (fun y : {y : R // y ∉ nbr Adj S} => ∃ a ∈ A, Adj a.1 y.1)).card := by
  classical
  set A' := A.map (Embedding.subtype _)
  have hval : (Finset.univ.filter
      (fun y : {y : R // y ∉ nbr Adj S} => ∃ a ∈ A, Adj a.1 y.1)).card =
        #(nbr Adj A' \ nbr Adj S) := by
    rw [← card_map (Embedding.subtype _)]
    congr 1
    ext y
    simp [A', mem_nbr, and_comm]
  have hdisj : Disjoint S A' := Finset.disjoint_left.2 fun x hxS hxA ↦ by
    obtain ⟨a, -, rfl⟩ := mem_map.1 hxA
    exact a.2 hxS
  have h := hSmax (S ∪ A')
  unfold deficiency at h
  rw [card_union_of_disjoint hdisj, nbr_union, union_comm, ← card_sdiff_add_card,
    show #A' = #A from card_map _] at h
  rw [hval]
  omega

/-! ### Kőnig's theorem -/

section
variable [Finite V] {s t : Set V}

/-- An oriented matching and a vertex cover of the same size. -/
theorem indexed_matching_cover (h : G.IsBipartiteWith s t) :
    ∃ C : Set V, G.IsVertexCover C ∧
    ∃ (r : Fin C.ncard → s) (c : Fin C.ncard → t),
      Injective r ∧ Injective c ∧ ∀ i, G.Adj (r i) (c i) := by
  classical
  have := Fintype.ofFinite V
  let r : s → t → Prop := fun x y ↦ G.Adj x y
  obtain ⟨S, -, hS⟩ := exists_max_image (univ : Finset (Finset s)) (deficiency r) ⟨∅, mem_univ _⟩
  have hSmax : ∀ T, deficiency r T ≤ deficiency r S := fun T ↦ hS T (mem_univ T)
  -- Hall's theorem twice: `N(S)` into `S`, and `L \ S` into `R \ N(S)`
  obtain ⟨g, hginj, hgadj⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun (y : {y : t // y ∈ nbr r S}) (x : {x : s // x ∈ S}) ↦ r x.1 y.1)).1 (hall_nbr r hSmax)
  obtain ⟨f, hfinj, hfadj⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun (x : {x : s // x ∉ S}) (y : {y : t // y ∉ nbr r S}) ↦ r x.1 y.1)).1 (hall_compl r hSmax)
  -- the two matchings, as one family of edges `s(a i, b i)` with `a i ∈ s` and `b i ∈ t`
  let a : {y : t // y ∈ nbr r S} ⊕ {x : s // x ∉ S} → V :=
    Sum.elim (fun y ↦ ((g y).1 : V)) (fun x ↦ (x.1 : V))
  let b : {y : t // y ∈ nbr r S} ⊕ {x : s // x ∉ S} → V :=
    Sum.elim (fun y ↦ (y.1 : V)) (fun x ↦ ((f x).1 : V))
  have hab : ∀ i, G.Adj (a i) (b i) := by rintro (y | x); exacts [hgadj y, hfadj x]
  have has : ∀ i, a i ∈ s := by rintro (y | x); exacts [(g y).1.2, x.1.2]
  have hbt : ∀ i, b i ∈ t := by rintro (y | x); exacts [y.1.2, (f x).1.2]
  have ha : Injective a := by
    rintro (y | x) (y' | x') hyy'
    · exact congrArg Sum.inl (hginj (Subtype.ext (Subtype.ext hyy')))
    · exact absurd ((Subtype.ext hyy' : (g y).1 = x'.1) ▸ (g y).2) x'.2
    · exact absurd ((Subtype.ext hyy' : x.1 = (g y').1) ▸ (g y').2) x.2
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext hyy'))
  have hb : Injective b := by
    rintro (y | x) (y' | x') hyy'
    · exact congrArg Sum.inl (Subtype.ext (Subtype.ext hyy'))
    · exact absurd ((Subtype.ext hyy' : y.1 = (f x').1) ▸ y.2) (f x').2
    · exact absurd ((Subtype.ext hyy' : (f x).1 = y'.1) ▸ y'.2) (f x).2
    · exact congrArg Sum.inr (hfinj (Subtype.ext (Subtype.ext hyy')))
  -- the vertex cover `(L \ S) ∪ N(S)`
  let C : Set V := (fun x : s ↦ (x : V)) '' {x | x ∉ S} ∪ (fun y : t ↦ (y : V)) '' {y | y ∈ nbr r S}
  have hC : G.IsVertexCover C := by
    intro v w hvw
    rcases h.mem_of_adj hvw with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · by_cases hx : (⟨v, hv⟩ : s) ∈ S
      · exact Or.inr (Or.inr ⟨⟨w, hw⟩, (mem_nbr r).2 ⟨_, hx, hvw⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨⟨v, hv⟩, hx, rfl⟩)
    · by_cases hx : (⟨w, hw⟩ : s) ∈ S
      · exact Or.inl (Or.inr ⟨⟨v, hv⟩, (mem_nbr r).2 ⟨_, hx, hvw.symm⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨⟨w, hw⟩, hx, rfl⟩)
  have hdisj : Disjoint ((fun x : s ↦ (x : V)) '' {x | x ∉ S})
      ((fun y : t ↦ (y : V)) '' {y | y ∈ nbr r S}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, hxy⟩
    exact h.disjoint.ne_of_mem x.2 y.2 hxy.symm
  let W := {y : t // y ∈ nbr r S} ⊕ {x : s // x ∉ S}
  have hc : Fintype.card W = C.ncard := by
    unfold C W
    rw [← Nat.card_eq_fintype_card, Set.ncard_union_eq hdisj,
      Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ Subtype.val_injective, Nat.card_sum, add_comm]
    rfl
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨C,hC,fun i => ⟨a (e i),has _⟩, fun i => ⟨b (e i),hbt _⟩, ?_, ?_, fun i => hab (e i)⟩
  · intro i j eq
    exact e.injective (ha (congrArg Subtype.val eq))
  · intro i j eq
    exact e.injective (hb (congrArg Subtype.val eq))

open Classical

omit [Finite V] in
/-- The squared biadjacency threshold forces a small cover of any forest. -/
theorem cover_of_below_threshold [Fintype V] (h : G.IsBipartiteWith s t) (forest : G.IsAcyclic)
    (k : ℕ)
    (small : let B := (adj G).submatrix (fun x : s => x.val) (fun y : t => y.val)
             ¬negDim ((invBudget k)⁻¹ • (1 : Matrix t t ℝ) - Bᵀ * B) k) :
    ∃ C : Set V, G.IsVertexCover C ∧ C.ncard < k := by
  obtain ⟨C,hC,r,c,hr,hc,matched⟩ := indexed_matching_cover h
  refine ⟨C,hC,?_⟩
  by_contra! b
  apply small
  exact forest_threshold forest (fun x : s => x.val) (fun y : t => y.val)
    (r ∘ Fin.castLE b) (c ∘ Fin.castLE b) Subtype.val_injective Subtype.val_injective
    (hr.comp (Fin.castLE_injective b)) (hc.comp (Fin.castLE_injective b))
    (fun i j => h.disjoint.ne_of_mem i.property j.property)
    (fun i => matched (Fin.castLE b i))


end

open Classical

/-- Acyclicity forbids a four-cycle. -/
theorem common_unique (forest : G.IsAcyclic) {x y a b : V}
    (xy : x ≠ y) (xa : G.Adj x a) (ya : G.Adj y a)
    (xb : G.Adj x b) (yb : G.Adj y b) : a = b := by
  by_contra ab
  let D := G.deleteEdges {s(x,a)}
  have cut : ¬ D.Reachable x a :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp forest xa)
  have p : D.Adj x b := by
    refine deleteEdges_adj.mpr ⟨xb,?_⟩
    simp [Ne.symm ab, xa.ne]
  have q : D.Adj y b := by
    refine deleteEdges_adj.mpr ⟨yb,?_⟩
    simp [xy.symm, ya.ne]
  have r : D.Adj y a := by
    refine deleteEdges_adj.mpr ⟨ya,?_⟩
    simp [xy.symm, ya.ne]
  exact cut (p.reachable.trans (q.symm.reachable.trans r.reachable))

/-- A direct hub edge precludes a simultaneous connector. -/
theorem no_triangle (forest : G.IsAcyclic) {x y a : V}
    (xy : G.Adj x y) (xa : G.Adj x a) (ya : G.Adj y a) : False := by
  let D := G.deleteEdges {s(x,y)}
  have cut : ¬ D.Reachable x y :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp forest xy)
  have p : D.Adj x a := by
    refine deleteEdges_adj.mpr ⟨xa,?_⟩
    simp [ya.ne.symm, xy.ne]
  have q : D.Adj y a := by
    refine deleteEdges_adj.mpr ⟨ya,?_⟩
    simp [xy.ne.symm, xa.ne.symm]
  exact cut (p.reachable.trans q.symm.reachable)

section Cover
variable [Fintype V] (C : Set V)

def incidence (G : SimpleGraph V) : Matrix C (↥(Cᶜ)) ℝ :=
  (adj G).submatrix Subtype.val Subtype.val

def outside (G : SimpleGraph V) (x : C) : ℕ :=
  #{a : ↥(Cᶜ) | G.Adj x a}

def shared (G : SimpleGraph V) (x y : C) : ℕ :=
  #{a : ↥(Cᶜ) | G.Adj x a ∧ G.Adj y a}

theorem shared_le_one (forest : G.IsAcyclic) {x y : C} (xy : x ≠ y) :
    shared C G x y ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨_, xa, ya⟩ := Finset.mem_filter.mp ha
  obtain ⟨_, xb, yb⟩ := Finset.mem_filter.mp hb
  exact Subtype.ext (common_unique forest (fun eq => xy (Subtype.ext eq)) xa ya xb yb)

theorem gram_entry (G : SimpleGraph V) (x y : C) :
    (incidence C G * (incidence C G)ᵀ) x y = (shared C G x y : ℝ) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, incidence, adj, submatrix_apply,
    adjMatrix_apply, shared, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> norm_num <;> tauto

theorem gram_diag (G : SimpleGraph V) (x : C) :
    (incidence C G * (incidence C G)ᵀ) x x = (outside C G x : ℝ) := by
  simp [gram_entry, shared, outside]

omit [Fintype V] in
theorem cover_blocks (cover : G.IsVertexCover C) :
    (adj G).submatrix (Equiv.Set.sumCompl C) (Equiv.Set.sumCompl C) =
    fromBlocks ((adj G).submatrix Subtype.val Subtype.val)
      (incidence C G) (incidence C G)ᵀ 0 := by
  ext (x|x) (y|y)
  · rfl
  · rfl
  · exact (G.isSymm_adjMatrix (α := ℝ)).apply _ _
  · have miss : ¬ G.Adj x y := fun e => (cover e).elim x.property y.property
    change G.adjMatrix ℝ x.val y.val = 0
    simp [adjMatrix_apply, miss]

private theorem degree_as_sum {U : Type} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (i : U) : H.degree i = ∑ j, if H.Adj i j then (1 : ℕ) else 0 := by
  rw [← card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext
  simp

theorem split_degree (G : SimpleGraph V) (x : C) :
    G.degree x.val = (G.induce C).degree x + outside C G x := by
  rw [degree_as_sum, degree_as_sum, ← Fintype.sum_subtype_add_sum_subtype (· ∈ C)]
  congr 1
  change (∑ i : ↥(Cᶜ), if G.Adj x.val i.val then (1 : ℕ) else 0) = _
  simp [outside]

theorem degree_of_outside (cover : G.IsVertexCover C) (y : ↥(Cᶜ)) :
    G.degree y.val = ∑ i : C, if G.Adj i.val y.val then (1 : ℕ) else 0 := by
  rw [degree_as_sum, ← Fintype.sum_subtype_add_sum_subtype (· ∈ C)]
  have z : ∀ j : ↥(Cᶜ), ¬ G.Adj y.val j.val := fun j e => (cover e).elim y.property j.property
  have symm (i : C) : G.Adj y.val i.val ↔ G.Adj i.val y.val := G.adj_comm _ _
  change (∑ i : C, if G.Adj y.val i.val then (1 : ℕ) else 0) +
    (∑ j : ↥(Cᶜ), if G.Adj y.val j.val then (1 : ℕ) else 0) = _
  simp [z, symm]

theorem sum_outside (cover : G.IsVertexCover C) :
    (∑ i : C, outside C G i) = ∑ y : ↥(Cᶜ), G.degree y.val := by
  simp_rw [degree_of_outside C cover]
  rw [Finset.sum_comm]
  simp [outside]

theorem cover_edge_count (cover : G.IsVertexCover C) :
    (G.induce C).edgeFinset.card + ∑ i : C, outside C G i = G.edgeFinset.card := by
  have total := G.sum_degrees_eq_twice_card_edges
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ C)] at total
  have sum : (∑ i : C, G.degree i.val) =
      2*(G.induce C).edgeFinset.card + ∑ i : C, outside C G i := by
    simp_rw [split_degree C G]
    rw [Finset.sum_add_distrib, sum_degrees_eq_twice_card_edges]
  rw [sum] at total
  have e := sum_outside C cover
  change 2*(G.induce C).edgeFinset.card + (∑ i : C, outside C G i) +
    (∑ y : ↥(Cᶜ), G.degree y.val) = _ at total
  omega

/-- The internal edges and excess nonhub degrees cost exactly h-1 in a tree. -/
theorem cover_excess [Nontrivial V] (tree : G.IsTree) (cover : G.IsVertexCover C) :
    (G.induce C).edgeFinset.card + (∑ y : ↥(Cᶜ), (G.degree y.val - 1)) + 1 = C.ncard := by
  have count := cover_edge_count C cover
  rw [sum_outside C cover] at count
  have split : (∑ y : ↥(Cᶜ), G.degree y.val) =
      (∑ y : ↥(Cᶜ), (G.degree y.val - 1)) + (Cᶜ : Set V).ncard := by
    rw [← Set.fintypeCard_eq_ncard]
    have ones : Fintype.card (↥(Cᶜ)) = ∑ _ : ↥(Cᶜ), (1 : ℕ) := by simp
    rw [ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    exact (Nat.sub_add_cancel (tree.preconnected.degree_pos_of_nontrivial y.val)).symm
  have total := tree.card_edgeFinset
  have size := Set.ncard_add_ncard_compl C
  rw [Nat.card_eq_fintype_card] at size
  omega

/-- Removing edges to nonleaves and edges among hubs deletes at most 2(h-1). -/
theorem bounded_deletions [Nontrivial V] (tree : G.IsTree) (cover : G.IsVertexCover C) :
    (G.induce C).edgeFinset.card +
      (∑ y : ↥(Cᶜ), if 2 ≤ G.degree y.val then G.degree y.val else 0)
      ≤ 2 * (C.ncard - 1) := by
  have h := cover_excess C tree cover
  have b : (∑ y : ↥(Cᶜ), if 2 ≤ G.degree y.val then G.degree y.val else 0)
      ≤ 2 * (∑ y : ↥(Cᶜ), (G.degree y.val - 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => by split <;> omega
  omega

theorem shared_sum (cover : G.IsVertexCover C) :
    (∑ i : C, ∑ j : C, shared C G i j) = ∑ y : ↥(Cᶜ), (G.degree y.val)^2 := by
  have count (i j : C) : shared C G i j =
      ∑ y : ↥(Cᶜ), (if G.Adj i.val y.val then 1 else 0) *
        (if G.Adj j.val y.val then 1 else 0) := by
    unfold shared
    rw [← Nat.cast_id (Finset.card _), ← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro y _
    by_cases a : G.Adj i.val y.val <;> by_cases b : G.Adj j.val y.val <;> simp [a,b]
  simp_rw [count, degree_of_outside C cover, sq]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset C))
    (t := (Finset.univ : Finset (↥(Cᶜ))))]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

theorem exact_cover_of_below_threshold {s t : Set V} (h : G.IsBipartiteWith s t)
    (forest : G.IsAcyclic) (k : ℕ) (size : k ≤ Fintype.card V)
    (small : let B := (adj G).submatrix (fun x : s => x.val) (fun y : t => y.val)
             ¬negDim ((invBudget (k+1))⁻¹ • (1 : Matrix t t ℝ) - Bᵀ * B) (k+1)) :
    ∃ C : Set V, G.IsVertexCover C ∧ C.ncard = k := by
  obtain ⟨D,hD,hd⟩ := cover_of_below_threshold h forest _ small
  have hle : G.vertexCoverNum ≤ (k : ℕ∞) := by
    apply hD.vertexCoverNum_le.trans
    rw [← (Set.toFinite D).cast_ncard_eq]
    exact_mod_cast (Nat.le_of_lt_succ hd)
  have hv : (k : ℕ∞) ≤ ENat.card V := by simpa using size
  obtain ⟨S,hs,hS⟩ := exists_of_le_vertexCoverNum k hle hv
  rw [← (Set.toFinite S).cast_ncard_eq] at hs
  exact ⟨S,hS,by exact_mod_cast hs⟩

/-- Contract the nonhub two-edge paths. A nonhub of higher degree gives a clique. -/
def hubGraph (G : SimpleGraph V) : SimpleGraph C where
  Adj x y := x ≠ y ∧ ∃ u : ↥(Cᶜ), G.Adj x u ∧ G.Adj y u
  symm := ⟨by rintro x y ⟨ne,u,hx,hy⟩; exact ⟨ne.symm,u,hy,hx⟩⟩
  loopless := ⟨by rintro x ⟨ne,_⟩; exact ne rfl⟩

omit [Fintype V] in
theorem hub_connected [Nontrivial V] (tree : G.IsTree) (cover : G.IsVertexCover C)
    (noDirect : ∀ x y : C, ¬ G.Adj x y) : (hubGraph C G).Connected := by
  have proj : ∀ v : V, ∃ x : C, (v ∈ C → x.val = v) ∧ (v ∉ C → G.Adj x.val v) := by
    intro v
    by_cases hv : v ∈ C
    · exact ⟨⟨v,hv⟩,fun _ => rfl, fun h => (h hv).elim⟩
    obtain ⟨w,hw⟩ := tree.preconnected.exists_adj_of_nontrivial v
    exact ⟨⟨w,(cover hw).resolve_left hv⟩,fun h => (hv h).elim, fun _ => hw.symm⟩
  choose f hf using proj
  have fix (x : C) : f x.val = x := Subtype.ext ((hf _).1 x.property)
  have step (x : C) (w : V) (e : G.Adj x w) :
      (hubGraph C G).Reachable x (f w) := by
    by_cases eq : x = f w
    · rw [eq]
    have hw : w ∉ C := fun h => noDirect x ⟨w,h⟩ e
    exact Adj.reachable (G := hubGraph C G) ⟨eq,⟨w,hw⟩,e,(hf _).2 hw⟩
  have edge {v w : V} (e : G.Adj v w) : (hubGraph C G).Reachable (f v) (f w) := by
    rcases cover e with hv|hw
    · rw [show f v = ⟨v,hv⟩ from fix ⟨v,hv⟩]
      exact step _ _ e
    · rw [show f w = ⟨w,hw⟩ from fix ⟨w,hw⟩]
      exact (step _ _ e.symm).symm
  have walk {v w : V} (p : G.Walk v w) : (hubGraph C G).Reachable (f v) (f w) := by
    induction p with
    | nil => exact Reachable.rfl
    | cons e _ ih => exact (edge e).trans ih
  rw [connected_iff]
  refine ⟨fun x y => ?_,tree.connected.nonempty.map f⟩
  obtain ⟨p⟩ := tree.connected x.val y.val
  simpa only [fix] using walk p

theorem shared_entry (forest : G.IsAcyclic) (x y : C) :
    shared C G x y = (if x = y then outside C G x else 0)
      + (if (hubGraph C G).Adj x y then 1 else 0) := by
  by_cases h : x = y
  · subst y
    simp [shared,outside]
  simp only [h,ite_false, zero_add]
  have one := shared_le_one C forest h
  have pos : 0 < shared C G x y ↔ (hubGraph C G).Adj x y := by
    simp only [shared, Finset.card_pos, hubGraph, h, ne_eq, not_false_eq_true,
      true_and, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ]
  by_cases a : (hubGraph C G).Adj x y
  · have := pos.mpr a
    simp only [a, ite_true]
    omega
  · have := mt pos.mp a
    simp only [a, ite_false]
    omega

theorem hub_tree [Nontrivial V] (tree : G.IsTree) (cover : G.IsVertexCover C)
    (noDirect : ∀ x y : C, ¬ G.Adj x y)
    (low : ∀ y : ↥(Cᶜ), G.degree y.val ≤ 2) :
    (hubGraph C G).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  have hc := hub_connected C tree cover noDirect
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have excess := cover_excess C tree cover
  have point (i : C) : (∑ j : C, shared C G i j) = outside C G i + (hubGraph C G).degree i := by
    simp_rw [shared_entry C tree.isAcyclic]
    rw [Finset.sum_add_distrib, degree_as_sum]
    simp
  have e := shared_sum C cover
  simp_rw [point] at e
  rw [Finset.sum_add_distrib, (hubGraph C G).sum_degrees_eq_twice_card_edges,
    sum_outside C cover] at e
  have d (y : ↥(Cᶜ)) : G.degree y.val ^ 2 = G.degree y.val + 2 * (G.degree y.val - 1) := by
    have p := tree.preconnected.degree_pos_of_nontrivial y.val
    have u := low y
    rcases (show G.degree y.val = 1 ∨ G.degree y.val = 2 by omega) with h|h <;> rw [h] <;> decide
  simp_rw [d] at e
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at e
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card,
    Set.fintypeCard_eq_ncard]
  omega
end Cover


private theorem tree_of_parent [Finite V] (conn : G.Connected)
    (root : V) (parent : V → V)
    (h : ∀ v w, G.Adj v w → (v ≠ root ∧ parent v = w) ∨ (w ≠ root ∧ parent w = v)) :
    G.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨conn,le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  let f (v : V) := s(v, parent v)
  have sub : G.edgeSet ⊆ f '' ({root}ᶜ : Set V) := by
    intro e he
    induction e using Sym2.ind with
    | _ v w =>
      rcases h v w he with ⟨ne,eq⟩|⟨ne,eq⟩
      · exact ⟨v,ne,by simp [f,eq]⟩
      · exact ⟨w,ne,by unfold f; rw [eq,Sym2.eq_swap]⟩
  have le := (Set.ncard_mono sub).trans Set.ncard_image_le
  have size := Set.ncard_add_ncard_compl ({root} : Set V)
  rw [Set.ncard_singleton] at size
  change G.edgeSet.ncard + 1 ≤ Nat.card V
  omega

namespace Odd
variable (s m : ℕ)
abbrev Node := Vert (Option (Fin s)) (Connector s m) (leaves s m)

private def parent : Node s m → Node s m
  | .inl none => .inl none
  | .inl (some i) =>
      if hi : b s m ≤ i.val then .inr (.inl ⟨i,hi⟩) else .inl none
  | .inr (.inl _) => .inl none
  | .inr (.inr p) => .inl p.1

theorem connected : (graph s m).Connected := by
  have middle (e : Connector s m) :
      (graph s m).Adj (.inl none) (.inr (.inl e)) := by
    simp [graph, build, fromRel_adj]
  have hub (i : Option (Fin s)) : (graph s m).Reachable (.inl none) (.inl i) := by
    cases i with
    | none => exact Reachable.rfl
    | some x =>
      by_cases h : b s m ≤ x.val
      · refine (middle ⟨x,h⟩).reachable.trans (Adj.reachable ?_)
        simp [graph, build, fromRel_adj]
      · apply Adj.reachable
        simp [graph, build, fromRel_adj, Nat.lt_of_not_le h]
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl none, ?_⟩
  rintro (i|e|p)
  · exact hub i
  · exact (middle e).reachable
  · refine (hub p.1).trans (Adj.reachable ?_)
    simp [graph, build, fromRel_adj]

theorem tree : (graph s m).IsTree := by
  refine tree_of_parent (connected s m) (.inl none) (parent s m) ?_
  rintro (i|e|p) (j|g|q) edge <;> simp [graph, build, fromRel_adj] at edge
  · rcases edge.2 with ⟨rfl,x,rfl,hx⟩|⟨rfl,x,rfl,hx⟩ <;> simp [parent,Nat.not_le.mpr hx]
  · rcases edge with rfl|rfl
    · simp [parent]
    · simp [parent,g.property]
  · subst i
    simp [parent]
  · rcases edge with rfl|rfl
    · simp [parent]
    · simp [parent,e.property]
  · subst j
    simp [parent]
end Odd
end
end Trees335

namespace Trees335
open Classical
variable {V : Type} {G : SimpleGraph V} {C : Set V}

theorem high_to_center (tree : G.IsTree) (cover : G.IsVertexCover C) (o : C)
    (direct : ∀ i j : C, i ≠ o → j ≠ o → ¬G.Adj i j)
    (separate : ∀ i j : C, i ≠ o → j ≠ o → ¬(hubGraph C G).Adj i j)
    (x : C) (hx : x ≠ o) :
    (hubGraph C G).Adj x o ↔ ¬ G.Adj x o := by
  constructor
  · rintro ⟨_,u,hx',ho⟩ edge
    exact no_triangle tree.isAcyclic edge hx' ho
  intro noEdge
  by_contra noConn
  let P (v : V) := v = x.val ∨ G.Adj x v
  have step {v w : V} (pv : P v) (e : G.Adj v w) : P w := by
    rcases pv with rfl|a
    · exact Or.inr e
    have vn : v ∉ C := by
      intro hv
      by_cases ho : (⟨v,hv⟩ : C) = o
      · exact noEdge (by rw [← ho]; exact a)
      exact direct x ⟨v,hv⟩ hx ho a
    have hw := (cover e).resolve_left vn
    left
    by_contra ne
    have other : x ≠ (⟨w,hw⟩ : C) := fun eq => ne (congrArg Subtype.val eq.symm)
    have conn : (hubGraph C G).Adj x ⟨w,hw⟩ := ⟨other,⟨v,vn⟩,a,e.symm⟩
    by_cases ho : (⟨w,hw⟩ : C) = o
    · exact noConn (ho ▸ conn)
    exact separate x ⟨w,hw⟩ hx ho conn
  have walk {v w : V} (p : G.Walk v w) : P v → P w := by
    induction p with
    | nil => exact id
    | cons e _ ih => exact fun pv => ih (step pv e)
  obtain ⟨p⟩ := tree.connected x.val o.val
  exact (walk p (Or.inl rfl)).elim (fun e => hx (Subtype.ext e.symm)) noEdge

theorem high_separation_degree [Fintype V] (cover : G.IsVertexCover C) (o : C)
    (separate : ∀ i j : C, i ≠ o → j ≠ o → ¬(hubGraph C G).Adj i j)
    (y : ↥(Cᶜ)) : G.degree y.val ≤ 2 := by
  rw [degree_of_outside C cover y, Finset.sum_boole, Nat.cast_id]
  let S := Finset.univ.filter fun i : C => G.Adj i.val y.val
  have one : (S.erase o).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨ino,hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨jno,hj⟩ := Finset.mem_erase.mp hj
    by_contra ne
    exact separate i j ino jno ⟨ne,y,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩
  change S.card ≤ 2
  by_cases h : o ∈ S
  · rw [Finset.card_erase_of_mem h] at one
    omega
  · rw [Finset.erase_eq_of_notMem h] at one
    omega


section Pattern
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

/-- Recover neighborhood multiplicities from the counts of common neighbors. -/
private theorem upper_fibers (p : A → Set I) (S : Set I) :
    #{a | S ⊆ p a} = ∑ T : Set I, if S ⊆ T then #{a | p a = T} else 0 := by
  have h := Finset.sum_fiberwise' Finset.univ p (fun T => if S ⊆ T then (1 : ℕ) else 0)
  simpa [Finset.sum_const, mul_ite] using h.symm

theorem pattern_equiv (p : A → Set I) (q : B → Set I)
    (h : ∀ S : Set I, #{a | S ⊆ p a} = #{b | S ⊆ q b}) :
    ∃ e : A ≃ B, ∀ a, q (e a) = p a := by
  have exactCount (S : Set I) : #{a | p a = S} = #{b | q b = S} := by
    by_contra neq
    let bad := Finset.univ.filter fun T : Set I => #{a | p a = T} ≠ #{b | q b = T}
    obtain ⟨T,ht,hmax⟩ := Finset.exists_max_image bad Set.ncard
      ⟨S,mem_filter.mpr ⟨mem_univ _,neq⟩⟩
    have eq := h T
    rw [upper_fibers p, upper_fibers q, ← Finset.add_sum_erase _ _ (mem_univ T),
      ← Finset.add_sum_erase _ (fun U => if T ⊆ U then #{b | q b = U} else 0) (mem_univ T)] at eq
    have tail : (∑ U ∈ Finset.univ.erase T, if T ⊆ U then #{a | p a = U} else 0) =
        ∑ U ∈ Finset.univ.erase T, if T ⊆ U then #{b | q b = U} else 0 := by
      apply Finset.sum_congr rfl
      intro U hu
      by_cases le : T ⊆ U
      · simp only [le,ite_true]
        by_contra b
        have strict : T ⊂ U := lt_of_le_of_ne le (mem_erase.mp hu).1.symm
        exact (Set.ncard_lt_ncard strict).not_ge (hmax U (mem_filter.mpr ⟨mem_univ _,b⟩))
      · simp [le]
    rw [tail] at eq
    exact (mem_filter.mp ht).2 (by simpa using eq)
  let f (S : Set I) : {a // p a = S} ≃ {b // q b = S} := Fintype.equivOfCardEq
    (by rw [Fintype.card_subtype,Fintype.card_subtype]; exact exactCount S)
  refine ⟨(Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv q)), fun a => ?_⟩
  exact (f (p a) ⟨a,rfl⟩).property
end Pattern


section Reconstruction
variable {W : Type} {H : SimpleGraph W} {D : Set W}

/-- The hub and nonhub bijections give a graph isomorphism. -/
theorem cover_iso (cover : G.IsVertexCover C) (other : H.IsVertexCover D)
    (e : C ≃ D) (f : ↥(Cᶜ) ≃ ↥(Dᶜ))
    (direct : ∀ i j : C, H.Adj (e i) (e j) ↔ G.Adj i j)
    (links : ∀ i : C, ∀ y : ↥(Cᶜ), H.Adj (e i) (f y) ↔ G.Adj i y) :
    Nonempty (G ≃g H) := by
  let g := (Equiv.Set.sumCompl C).symm.trans
    ((Equiv.sumCongr e f).trans (Equiv.Set.sumCompl D))
  have eq (x : C ⊕ ↥(Cᶜ)) :
      g (Equiv.Set.sumCompl C x) = Equiv.Set.sumCompl D (Equiv.sumCongr e f x) := by
    simp [g]
  refine ⟨⟨g,?_⟩⟩
  intro a b
  obtain ⟨u,rfl⟩ := (Equiv.Set.sumCompl C).surjective a
  obtain ⟨v,rfl⟩ := (Equiv.Set.sumCompl C).surjective b
  rw [eq,eq]
  rcases u with i|x <;> rcases v with j|y
  · exact direct i j
  · exact links i y
  · exact (H.adj_comm _ _).trans ((links j x).trans (G.adj_comm _ _))
  · exact iff_of_false (fun h => (other h).elim (f x).property (f y).property)
      (fun h => (cover h).elim x.property y.property)

variable [Fintype V] [Fintype W]

private theorem neighborhood_size (cover : G.IsVertexCover C) (y : ↥(Cᶜ)) :
    {i : C | G.Adj i y}.ncard = G.degree y.val := by
  rw [degree_of_outside C cover, Finset.sum_boole, Nat.cast_id,
    ← Set.fintypeCard_eq_ncard, Fintype.card_subtype]
  rfl

/-- If nonhubs have degree at most two, internal edges and the Gram entries
of the incidence matrix determine the graph up to isomorphism. -/
theorem gram_reconstruct (cover : G.IsVertexCover C) (other : H.IsVertexCover D)
    (e : C ≃ D) (size : Fintype.card V = Fintype.card W)
    (low : ∀ y : ↥(Cᶜ), G.degree y.val ≤ 2)
    (low' : ∀ y : ↥(Dᶜ), H.degree y.val ≤ 2)
    (direct : ∀ i j : C, H.Adj (e i) (e j) ↔ G.Adj i j)
    (gram : ∀ i j : C, shared C G i j = shared D H (e i) (e j)) :
    Nonempty (G ≃g H) := by
  let p (y : ↥(Cᶜ)) := {i : C | G.Adj i y}
  let q (y : ↥(Dᶜ)) := {i : C | H.Adj (e i) y}
  have sm (y : ↥(Cᶜ)) : (p y).ncard ≤ 2 :=
    (neighborhood_size cover y).le.trans (low y)
  have sm' (y : ↥(Dᶜ)) : (q y).ncard ≤ 2 := by
    change (e ⁻¹' {i : D | H.Adj i y}).ncard ≤ 2
    rw [Set.ncard_preimage_of_injective_subset_range e.injective
      (by simp [e.surjective.range_eq]), neighborhood_size other]
    exact low' y
  have allS (S : Set C) : #{a | S ⊆ p a} = #{b | S ⊆ q b} := by
    rcases (show S.ncard = 0 ∨ S.ncard = 1 ∨ S.ncard = 2 ∨ 2 < S.ncard by omega)
      with hz|ho|ht|big
    · have := (Set.ncard_eq_zero (Set.toFinite S)).mp hz
      subst S
      have count := Fintype.card_congr e
      simp only [Set.empty_subset, filter_true, card_univ]
      rw [Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard,Set.ncard_compl,Set.ncard_compl,
        Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,size]
      rw [Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard] at count
      rw [count]
    · obtain ⟨i,rfl⟩ := Set.ncard_eq_one.mp ho
      simpa [p,q,shared] using gram i i
    · obtain ⟨i,j,_,rfl⟩ := Set.ncard_eq_two.mp ht
      simpa [p,q,shared,Set.insert_subset_iff] using gram i j
    · have left (a) : ¬ S ⊆ p a := fun s => big.not_ge ((Set.ncard_mono s).trans (sm a))
      have right (b) : ¬ S ⊆ q b := fun s => big.not_ge ((Set.ncard_mono s).trans (sm' b))
      simp [left,right]
  obtain ⟨f,hf⟩ := pattern_equiv p q allS
  refine cover_iso cover other e f direct ?_
  intro i y
  change i ∈ q (f y) ↔ i ∈ p y
  rw [hf]
end Reconstruction
end Trees335
