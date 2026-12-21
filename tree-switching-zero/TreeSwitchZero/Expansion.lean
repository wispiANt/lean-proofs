module

public import TreeSwitchZero.Restriction
public import TreeSwitchZero.Sharing

@[expose] public section


/-! Reduction of the expansion input to the local simple-visible inequality.
The marker for the equality case is X - 1. -/
namespace TreeSwitchZero
open Finset Matrix SimpleGraph TreeSwitch TreePilot Polynomial Module
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A local block with a simple root visible at the specified vertex. -/
noncomputable def visibleSimple (A : Matrix V V ℝ) (v : V) : Finset ℚ[X] :=
  (blocks A).filter fun f => ∃ l : ℝ, minpoly ℚ l = f ∧
    A.charpoly.roots.count l = 1 ∧ v ∈ supportAt A l

/-- The local tree estimate, including the obstruction in the equality case. -/
def LocalVisible : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    H.IsTree → ∀ v : W,
    let A := H.adjMatrix ℝ
    let D := visibleSimple A v
    2 * (blocks A).card ≤ Fintype.card W + D.card + 1 ∧
      (2 * (blocks A).card = Fintype.card W + D.card + 1 →
        X - 1 ∈ blocks A ∧ X - 1 ∉ D)

theorem root_iff_vector (A : Matrix V V ℝ) (ha : A.IsSymm) (l : ℝ) :
    l ∈ A.charpoly.roots ↔ ∃ x : V → ℝ, A *ᵥ x = l • x ∧ x ≠ 0 := by
  rw [← Multiset.count_pos, root_count A (isHermitian_iff_isSymm.mpr ha), finrank_pos_iff]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : End.eigenspace A.mulVecLin l)
    exact ⟨x, End.mem_eigenspace_iff.mp x.property, fun hz => hx (Subtype.ext hz)⟩
  · rintro ⟨x, hx, hn⟩
    exact ⟨⟨⟨x, End.mem_eigenspace_iff.mpr hx⟩, 0,
      fun h => hn (congrArg Subtype.val h)⟩⟩

theorem simple_visible_vector (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (l : ℝ) (h : minpoly ℚ l ∈ visibleSimple (G.adjMatrix ℝ) v)
    (x : V → ℝ) (hx : G.adjMatrix ℝ *ᵥ x = l • x) (hn : x ≠ 0) :
    x v ≠ 0 := by
  let A := G.adjMatrix ℝ
  obtain ⟨m, he, hc, hv⟩ := (mem_filter.mp h).2
  rw [conjugate_support G he] at hv
  have map_adj : (G.adjMatrix ℚ).map (algebraMap ℚ ℝ) = A := by
    ext i j
    simp [A, adjMatrix_apply]
  have eq := conjugate_count (G.adjMatrix ℚ) he
  rw [map_adj] at eq
  have dim : finrank ℝ (End.eigenspace A.mulVecLin l) = 1 := by
    rw [← root_count A (isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix), ← eq]
    exact hc
  unfold supportAt at hv
  obtain ⟨y, hy, hyv⟩ := (mem_filter.mp hv).2
  let a : End.eigenspace A.mulVecLin l := ⟨x, End.mem_eigenspace_iff.mpr hx⟩
  let b : End.eigenspace A.mulVecLin l := ⟨y, End.mem_eigenspace_iff.mpr hy⟩
  have top := (finrank_eq_one_iff_of_ne_zero a
    (fun h => hn (congrArg Subtype.val h))).mp dim
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (show b ∈ Submodule.span ℝ {a} by rw [top]; trivial)
  have hyx : c • x = y := congrArg Subtype.val hc
  intro hz
  exact hyv (by rw [← hyx]; simp [hz])

omit [Fintype V] [DecidableEq V] in
/-- Deleting the boundary edge disconnects its endpoints. A second neighbor
inside a connected induced subgraph would keep them connected. -/
theorem unique_boundary (G : SimpleGraph V) (ht : G.IsTree) (C : Finset V)
    (hc : (G.induce (C : Set V)).Connected) {w v : V} (hw : w ∉ C)
    (hv : v ∈ C) (edge : G.Adj w v) (i : V) (hi : i ∈ C) (hne : i ≠ v) :
    ¬ G.Adj w i := by
  intro hei
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic edge)
  let H := G.deleteEdges {s(w, v)}
  have adj : H.Adj w i := deleteEdges_adj.mpr ⟨hei, by
    simp [hne, edge.ne]⟩
  let f : G.induce (C : Set V) →g H := {
    toFun := fun a => a.val
    map_rel' := by
      intro a b hab
      have ha : a.val ≠ w := fun he => hw (he ▸ a.property)
      have hb : b.val ≠ w := fun he => hw (he ▸ b.property)
      exact deleteEdges_adj.mpr ⟨hab, by simp [ha, hb]⟩ }
  exact adj.reachable.trans ((hc ⟨i, hi⟩ ⟨v, hv⟩).map f)


/-- Flatten the connected components of G[U] to finite sets of ambient vertices.
Each piece has an edge to the complement of U and no edge to another piece. -/
theorem support_pieces (G : SimpleGraph V) (ht : G.IsTree) (U : Finset V)
    (hU : U ≠ univ) :
    ∃ (I : Type) (_ : Fintype I) (piece : I → Finset V),
      (∑ c, (piece c).card) = U.card ∧
      (∀ i ∈ U, ∃ c, i ∈ piece c) ∧
      (∀ c, (G.induce (piece c : Set V)).IsTree ∧
        (∀ i ∈ piece c, ∀ j ∈ U, j ∉ piece c → ¬ G.Adj i j) ∧
        ∃ v ∈ piece c, ∃ w ∉ U, G.Adj w v ∧
          ∀ i ∈ piece c, i ≠ v → ¬ G.Adj w i) := by
  let H := G.induce (U : Set V)
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let piece (c : H.ConnectedComponent) := c.supp.toFinset.image Subtype.val
  have mem (c : H.ConnectedComponent) (i : V) :
      i ∈ piece c ↔ ∃ h : i ∈ U, (⟨i, h⟩ : U) ∈ c.supp := by
    constructor
    · intro hi
      obtain ⟨⟨j,hj⟩, h, rfl⟩ := mem_image.mp hi
      exact ⟨hj, Set.mem_toFinset.mp h⟩
    · rintro ⟨hi,h⟩
      exact mem_image.mpr ⟨⟨i,hi⟩, Set.mem_toFinset.mpr h, rfl⟩
  refine ⟨H.ConnectedComponent, inferInstance, piece, ?_, ?_, ?_⟩
  · calc
      _ = ∑ c : H.ConnectedComponent, c.supp.ncard := by
        refine sum_congr rfl fun c _ => ?_
        unfold piece
        rw [card_image_of_injective _ Subtype.val_injective, Set.toFinset_card,
          c.ncard_supp, Nat.card_eq_fintype_card]
        exact Fintype.card_congr (Equiv.refl _)
      _ = U.card := by
        rw [H.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card]
        exact Fintype.card_coe U
  · intro i hi
    exact ⟨H.connectedComponentMk ⟨i,hi⟩, (mem _ _).mpr ⟨hi,rfl⟩⟩
  intro c
  let f : c.toSimpleGraph →g G.induce (piece c : Set V) := {
    toFun := fun a => ⟨a.val.val, (mem _ _).mpr ⟨a.val.property, a.property⟩⟩
    map_rel' := id }
  have conn : (G.induce (piece c : Set V)).Connected := by
    refine c.connected_toSimpleGraph.map f ?_
    rintro ⟨i,hi⟩
    obtain ⟨hi',h⟩ := (mem _ _).mp hi
    exact ⟨⟨⟨i,hi'⟩,h⟩, rfl⟩
  have sep : ∀ i ∈ piece c, ∀ j ∈ U, j ∉ piece c → ¬ G.Adj i j := by
    intro i hi j hj hn hij
    obtain ⟨hi',h⟩ := (mem _ _).mp hi
    exact hn ((mem _ _).mpr ⟨hj, c.mem_supp_of_adj_mem_supp h hij⟩)
  refine ⟨⟨conn, ht.isAcyclic.induce _⟩, sep, ?_⟩
  obtain ⟨u,hu⟩ := c.nonempty_supp
  obtain ⟨z,hz⟩ : ∃ z, z ∉ U := by
    by_contra! h
    exact hU (eq_univ_of_forall h)
  obtain ⟨p⟩ := ht.connected u.val z
  obtain ⟨⟨⟨v,w⟩,edge⟩, -, hv, hw⟩ := p.exists_boundary_dart (piece c : Set V)
    ((mem c _).mpr ⟨u.property, hu⟩) (fun h => hz ((mem c z).mp h).choose)
  exact ⟨v,hv,w,fun h => sep v hv w h hw edge, edge.symm,
    unique_boundary G ht _ conn hw hv edge.symm⟩


/-- The unshared-marker test in the component bound is the singleton
fiber test in the sharing identity. -/
private theorem marker_bonus {I F : Type} [Fintype I] [DecidableEq F]
    (touch : I → Finset F) (c : I) (m : F) :
    (m ∈ touch c ∧ m ∉ ((touch c).filter fun f =>
      2 ≤ (univ.filter fun a => f ∈ touch a).card)) ↔
    (m ∈ touch c ∧ (univ.filter fun a => m ∈ touch a).card = 1) := by
  by_cases h : m ∈ touch c
  · have pos : 0 < (univ.filter fun a => m ∈ touch a).card :=
      card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    simp only [mem_filter, h, true_and]
    omega
  · simp [h]

/-- Proper support unions satisfy the expansion estimate with no global
order assumption. A root representative is needed only for selected factors. -/
theorem proper_expansion (localBound : LocalVisible)
    (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.IsTree)
    (fs : Finset ℚ[X]) (r : ℚ[X] → ℝ)
    (hr : ∀ f ∈ fs, minpoly ℚ (r f) = f ∧ r f ∈ (G.adjMatrix ℝ).charpoly.roots)
    (U : Finset V) (hU : U ≠ univ)
    (hs : ∀ f ∈ fs, supportAt (G.adjMatrix ℝ) (r f) ⊆ U) :
    2 * fs.card - 1 ≤ U.card := by
  obtain ⟨I, inst, piece, total, cover, good⟩ := support_pieces G ht U hU
  let A := G.adjMatrix ℝ
  let touch (c : I) := fs.filter fun f => ∃ i ∈ piece c, i ∈ supportAt A (r f)
  let m : ℚ[X] := X - 1
  rw [← total]
  apply sharing univ fs touch (fun c => (piece c).card)
    (fun c _ => filter_subset _ _) _ m
  · intro c _
    obtain ⟨tree, sep, v, hv, w, hw, edge, unique⟩ := good c
    let C := piece c
    let H := G.induce (C : Set V)
    let B := H.adjMatrix ℝ
    let u : C := ⟨v,hv⟩
    let D := visibleSimple B u
    let shared := (touch c).filter fun f => 2 ≤ (univ.filter fun a => f ∈ touch a).card
    have bEq : A.submatrix (fun i : C => i.val) (fun i : C => i.val) = B := by
      ext i j
      simp [A, B, H, adjMatrix_apply]
    have restrict (f) (hf : f ∈ touch c) :
        ∃ x : V → ℝ, A *ᵥ x = r f • x ∧ (fun i : C => x i) ≠ 0 ∧
          B *ᵥ (fun i => x i) = r f • (fun i : C => x i) := by
      obtain ⟨hf', hit⟩ := mem_filter.mp hf
      rw [← bEq]
      exact restrict_support A U C (r f) (hs f hf')
        (fun i hi j hj hn => by simp [A, adjMatrix_apply, sep i hi j hj hn]) hit
    have htch : touch c ⊆ blocks B := by
      intro f hf
      obtain ⟨x, -, hn, hx⟩ := restrict f hf
      have hroot := (root_iff_vector B H.isSymm_adjMatrix (r f)).mpr ⟨_,hx,hn⟩
      exact mem_image.mpr ⟨r f, Multiset.mem_toFinset.mpr hroot, (hr f (mem_filter.mp hf).1).1⟩
    have hvis : D ⊆ (blocks B \ touch c) ∪ shared := by
      intro f hf
      by_cases h : f ∈ touch c
      · have hf' := (mem_filter.mp h).1
        obtain ⟨x, hx, hn, he⟩ := restrict f h
        have vis : v ∈ supportAt A (r f) := by
          have hmin := (hr f hf').1
          have hd : minpoly ℚ (r f) ∈ D := by rwa [hmin]
          unfold supportAt
          exact mem_filter.mpr ⟨mem_univ _, x, hx, simple_visible_vector H u _ hd _ he hn⟩
        obtain ⟨i, hi, hout⟩ := boundary_sharing A C (r f) v w
          (by simp [A, adjMatrix_apply, edge])
          (fun j hj hjv => by simp [A, adjMatrix_apply, unique j hj hjv])
          (fun hw' => hw (hs f hf' hw')) vis
        obtain ⟨d, hd⟩ := cover i (hs f hf' hi)
        have hd' : f ∈ touch d := mem_filter.mpr ⟨hf',i,hd,hi⟩
        exact mem_union_right _ (mem_filter.mpr ⟨h, one_lt_card.mpr
          ⟨c, mem_filter.mpr ⟨mem_univ _,h⟩, d, mem_filter.mpr ⟨mem_univ _,hd'⟩,
            fun eq => hout (by change i ∈ piece c; rwa [eq])⟩⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp hf).1, h⟩)
    obtain ⟨ineq, eq⟩ := localBound H tree u
    have card : Fintype.card (↥(C : Set V)) = C.card := Fintype.card_coe C
    rw [card] at ineq eq
    have bound := component_bound (blocks B) (touch c) D shared m C.card htch hvis ineq eq
    unfold shared at bound
    simp only [marker_bonus] at bound
    exact bound
  · intro f hf
    obtain ⟨x, hx, hn⟩ := (root_iff_vector A G.isSymm_adjMatrix (r f)).mp (hr f hf).2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    have vis : i ∈ supportAt A (r f) := by
      unfold supportAt
      exact mem_filter.mpr ⟨mem_univ _,x,hx,hi⟩
    obtain ⟨c,hc⟩ := cover i (hs f hf vis)
    exact ⟨c, mem_univ _, mem_filter.mpr ⟨hf,i,hc,vis⟩⟩


/-- The full pilot expansion statement follows from a local inequality
on finite trees, with X - 1 required only in case of equality. -/
theorem expansion_of_local_visible (h : LocalVisible) : Expansion := by
  intro n G _ ht _ A hn r hr J
  let U := J.biUnion (fun i => supportAt A (r i))
  by_cases full : U = univ
  · have le := card_le_univ J
    rw [Fintype.card_coe] at le
    change 2 * J.card - 1 ≤ U.card
    rw [full, card_univ, Fintype.card_fin]
    omega
  let s (f : ℚ[X]) := if hf : f ∈ blocks A then r ⟨f,hf⟩ else 0
  have eq (i : ↥(blocks A)) : s i.val = r i := dite_eq_left i.property
  rw [← card_image_of_injective J Subtype.val_injective]
  refine proper_expansion h G ht _ s ?_ U full ?_
  · intro f hf
    obtain ⟨i, -, rfl⟩ := mem_image.mp hf
    rw [eq]
    exact hr i
  · intro f hf
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
    rw [eq]
    exact fun _ hx => mem_biUnion.mpr ⟨i, hi, hx⟩

end TreeSwitchZero
