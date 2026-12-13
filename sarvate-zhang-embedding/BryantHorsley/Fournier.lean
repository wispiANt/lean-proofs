module

public import BryantHorsley.Colouring

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/-!
# Lemma 5.3: two cubic vertices incident to no bridge

In a minimal non-three-edge-colourable subgraph, deleting any edge gives a
colouring. The missing colours at the deleted edge's endpoints must be
disjoint; in particular the endpoint degrees sum to at least five. This
already forces two cubic vertices, so no theorem about cycles of cubic
vertices is needed. A bridge is impossible: permute the colours on one side
so that the missing colours agree, then restore the edge.
-/

namespace BryantHorsley

open SimpleGraph Finset Classical
open scoped Sym2

variable {V : Type*} [Fintype V]

noncomputable local instance (priority := high) (H : SimpleGraph V) : DecidableRel H.Adj :=
  fun _ _ => Classical.propDecidable _

private lemma neighborFinset_delete (H : SimpleGraph V) {u v : V} :
    (H.deleteEdges {s(u, v)}).neighborFinset u = (H.neighborFinset u).erase v := by
  ext w
  simp only [mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    Finset.mem_erase, Sym2.eq_iff, true_and]
  constructor
  · rintro ⟨ha, hn⟩
    exact ⟨fun h => hn (Or.inl h), ha⟩
  · rintro ⟨hn, ha⟩
    exact ⟨ha, fun h => h.elim hn (fun h => ha.ne h.2.symm)⟩

private lemma delete_degree (H : SimpleGraph V) {u v : V} (huv : H.Adj u v) :
    (H.deleteEdges {s(u, v)}).degree u + 1 = H.degree u := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_delete,
    card_erase_add_one ((H.mem_neighborFinset u v).mpr huv), card_neighborFinset_eq_degree]

omit [Fintype V] in
private lemma mem_deleted {H : SimpleGraph V} {e f : Sym2 V} :
    f ∈ (H.deleteEdges {e}).edgeSet ↔ f ∈ H.edgeSet ∧ f ≠ e := by
  induction f using Sym2.ind with
  | h x y => simp

private noncomputable def coloursAt {D : SimpleGraph V} (c : D.lineGraph.Coloring (Fin 3)) (v : V) :
    Finset (Fin 3) := univ.filter fun a => ∃ e : D.edgeSet, v ∈ e.val ∧ c e = a

private lemma avoids {D : SimpleGraph V} {c : D.lineGraph.Coloring (Fin 3)} {v : V}
    {a : Fin 3} (ha : a ∉ coloursAt c v) {e : D.edgeSet} (he : v ∈ e.val) : c e ≠ a :=
  fun h => ha (mem_filter.mpr ⟨mem_univ _, e, he, h⟩)

private lemma coloursAt_card_le {D : SimpleGraph V} (c : D.lineGraph.Coloring (Fin 3)) (v : V) :
    (coloursAt c v).card ≤ D.degree v := by
  let label : V → Fin 3 := fun w => if h : D.Adj v w then c ⟨s(v, w), D.mem_edgeSet.mpr h⟩ else 0
  rw [← card_neighborFinset_eq_degree]
  refine (card_le_card (t := (D.neighborFinset v).image label) ?_).trans card_image_le
  intro a ha
  obtain ⟨⟨e, he⟩, hv, rfl⟩ := (mem_filter.mp ha).2
  induction e using Sym2.ind with
  | h x y =>
    change v ∈ s(x, y) at hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact mem_image.mpr ⟨y, (D.mem_neighborFinset v y).mpr (D.mem_edgeSet.mp he), by
        simp [label, D.mem_edgeSet.mp he]⟩
    · have hyx := (D.mem_edgeSet.mp he).symm
      refine mem_image.mpr ⟨x, (D.mem_neighborFinset v x).mpr hyx, ?_⟩
      dsimp [label]
      rw [dite_eq_left hyx]
      exact congrArg (fun t : D.edgeSet => c t) (Subtype.ext Sym2.eq_swap)

omit [Fintype V] in
/-- Restore an edge whose two endpoints both miss the same colour. -/
private lemma restore {H : SimpleGraph V} {u v : V}
    (c : (H.deleteEdges {s(u, v)}).lineGraph.Coloring (Fin 3)) (a : Fin 3)
    (hmiss : ∀ e : (H.deleteEdges {s(u, v)}).edgeSet, u ∈ e.val ∨ v ∈ e.val → c e ≠ a) :
    H.lineGraph.Colorable 3 := by
  let paint : H.edgeSet → Fin 3 := fun e =>
    if h : e.val = s(u, v) then a else c ⟨e.val, mem_deleted.mpr ⟨e.2, h⟩⟩
  refine ⟨SimpleGraph.Coloring.mk paint ?_⟩
  intro e f hef
  obtain ⟨hne, x, hxe, hxf⟩ := lineGraph_adj_iff_exists.mp hef
  have one : ∀ (e f : H.edgeSet), e ≠ f → e.val = s(u, v) → x ∈ e.val → x ∈ f.val →
      paint f ≠ paint e := by
    intro e f hne he hxe hxf
    have hf : f.val ≠ s(u, v) := fun h => hne (Subtype.ext (he.trans h.symm))
    rw [he, Sym2.mem_iff] at hxe
    simp only [paint, dite_eq_left he, dite_eq_right hf]
    exact hmiss _ (hxe.elim (fun h => Or.inl (h ▸ hxf)) (fun h => Or.inr (h ▸ hxf)))
  by_cases he : e.val = s(u, v)
  · exact (one e f hne he hxe hxf).symm
  by_cases hf : f.val = s(u, v)
  · exact one f e hne.symm hf hxf hxe
  simp only [paint, dite_eq_right he, dite_eq_right hf]
  apply c.valid
  exact lineGraph_adj_iff_exists.mpr ⟨fun h => hne (Subtype.ext (congrArg (fun e : (H.deleteEdges {s(u, v)}).edgeSet => e.val) h)),
    x, hxe, hxf⟩

private lemma colorable_of_small_sum {H : SimpleGraph V} {u v : V} (huv : H.Adj u v)
    (h : H.degree u + H.degree v ≤ 4)
    (c : (H.deleteEdges {s(u, v)}).lineGraph.Coloring (Fin 3)) : H.lineGraph.Colorable 3 := by
  have hu := coloursAt_card_le c u
  have hv := coloursAt_card_le c v
  have hdu := delete_degree H huv
  have hdv : (H.deleteEdges {s(u, v)}).degree v + 1 = H.degree v := by
    rw [Sym2.eq_swap (a := u) (b := v)]
    exact delete_degree H huv.symm
  have hcard := Finset.card_union_le (coloursAt c u) (coloursAt c v)
  have hlt : (coloursAt c u ∪ coloursAt c v).card < (univ : Finset (Fin 3)).card := by
    simp only [card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_union, not_or] at ha
  exact restore c a (fun e he => he.elim (avoids ha.1) (avoids ha.2))

omit [Fintype V] in
private lemma reach_iff_of_mem {D : SimpleGraph V} {u x y : V} (e : D.edgeSet)
    (hx : x ∈ e.val) (hy : y ∈ e.val) : D.Reachable u x ↔ D.Reachable u y := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b =>
    have hab := (D.mem_edgeSet.mp he).reachable
    change x ∈ s(a, b) at hx
    change y ∈ s(a, b) at hy
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    · rfl
    · exact ⟨fun h => h.trans hab, fun h => h.trans hab.symm⟩
    · exact ⟨fun h => h.trans hab.symm, fun h => h.trans hab⟩
    · rfl

private lemma colorable_of_bridge {H : SimpleGraph V} {u v : V}
    (huv : H.Adj u v) (hdeg : ∀ x, H.degree x ≤ 3) (hb : H.IsBridge s(u, v))
    (c : (H.deleteEdges {s(u, v)}).lineGraph.Coloring (Fin 3)) : H.lineGraph.Colorable 3 := by
  let D := H.deleteEdges {s(u, v)}
  have missing : ∀ x, D.degree x ≤ 2 → ∃ a : Fin 3, a ∉ coloursAt c x := by
    intro x hx
    have hlt : (coloursAt c x).card < (univ : Finset (Fin 3)).card := by
      simpa using (coloursAt_card_le c x).trans_lt (show D.degree x < 3 by omega)
    obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card hlt
    exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := missing u (by
    change (H.deleteEdges {s(u, v)}).degree u ≤ 2
    have := delete_degree H huv
    have := hdeg u
    omega)
  obtain ⟨b, hb'⟩ := missing v (by
    have h : D = H.deleteEdges {s(v, u)} := by rw [Sym2.eq_swap]
    rw [h]
    have := delete_degree H huv.symm
    have := hdeg v
    omega)
  let swap := Equiv.swap a b
  let paint : D.edgeSet → Fin 3 := fun e =>
    if ∃ x ∈ e.val, D.Reachable u x then swap (c e) else c e
  have atVertex (e : D.edgeSet) {x : V} (hx : x ∈ e.val) :
      paint e = if D.Reachable u x then swap (c e) else c e := by
    have he : (∃ y ∈ e.val, D.Reachable u y) ↔ D.Reachable u x :=
      ⟨fun ⟨y, hy, hr⟩ => (reach_iff_of_mem e hy hx).mp hr, fun hr => ⟨x, hx, hr⟩⟩
    simp [paint, he]
  let c' : D.lineGraph.Coloring (Fin 3) := SimpleGraph.Coloring.mk paint (by
    intro e f h
    obtain ⟨_, x, hxe, hxf⟩ := lineGraph_adj_iff_exists.mp h
    rw [atVertex e hxe, atVertex f hxf]
    split_ifs
    · exact swap.injective.ne (c.valid h)
    · exact c.valid h)
  apply restore c' b
  intro e he
  change paint e ≠ b
  rcases he with he | he
  · rw [atVertex e he, ite_eq_left (Reachable.refl _)]
    exact fun h => avoids ha he (swap.injective (h.trans (Equiv.swap_apply_left a b).symm))
  · rw [atVertex e he, ite_eq_right (isBridge_iff.mp hb)]
    exact avoids hb' he

private lemma critical_subgraph (G : SimpleGraph V) (hn : ¬ G.lineGraph.Colorable 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ¬ H.lineGraph.Colorable 3 ∧
      ∀ u v, H.Adj u v → (H.deleteEdges {s(u, v)}).lineGraph.Colorable 3 := by
  let P (n : ℕ) := ∃ H : SimpleGraph V, H ≤ G ∧ ¬ H.lineGraph.Colorable 3 ∧ H.edgeFinset.card = n
  have hex : ∃ n, P n := ⟨_, G, le_rfl, hn, rfl⟩
  obtain ⟨H, hHG, hH, hc⟩ := Nat.find_spec hex
  refine ⟨H, hHG, hH, ?_⟩
  intro u v huv
  by_contra h
  let D := H.deleteEdges {s(u, v)}
  have hle : D ≤ H := deleteEdges_le _
  have hsub := edgeFinset_subset_edgeFinset.mpr hle
  have hmem : s(u, v) ∈ H.edgeFinset := (mem_edgeFinset (G := H)).mpr (H.mem_edgeSet.mpr huv)
  have hnot : s(u, v) ∉ D.edgeFinset := fun h => (mem_deleted.mp ((mem_edgeFinset (G := D)).mp h)).2 rfl
  have hlt : D.edgeFinset.card < H.edgeFinset.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun h => hnot (h.symm ▸ hmem)⟩)
  exact (not_lt_of_ge (Nat.find_min' hex (show P D.edgeFinset.card from
    ⟨D, hle.trans hHG, h, rfl⟩))) (hc ▸ hlt)

private lemma two_cubic {H : SimpleGraph V} (hbound : ∀ x, H.degree x ≤ 3)
    (hlarge : ∀ x y, H.Adj x y → 5 ≤ H.degree x + H.degree y)
    {u v : V} (huv : H.Adj u v) : ∃ x y, x ≠ y ∧ H.degree x = 3 ∧ H.degree y = 3 := by
  have step : ∀ x y, H.Adj x y → H.degree x = 3 →
      ∃ p q, p ≠ q ∧ H.degree p = 3 ∧ H.degree q = 3 := by
    intro x y hxy hx
    by_cases hy : H.degree y = 3
    · exact ⟨x, y, hxy.ne, hx, hy⟩
    have hy2 : H.degree y = 2 := by have := hbound y; have := hlarge x y hxy; omega
    have hcard : 1 < (H.neighborFinset y).card := by rw [card_neighborFinset_eq_degree, hy2]; decide
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hcard
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ H.neighborFinset y, z ≠ x := by
      by_cases h : p = x
      · exact ⟨q, hq, fun h' => hpq (h.trans h'.symm)⟩
      · exact ⟨p, hp, h⟩
    have hz3 : H.degree z = 3 := by
      have := hlarge y z ((H.mem_neighborFinset y z).mp hz)
      have := hbound z
      omega
    exact ⟨x, z, hzx.symm, hx, hz3⟩
  by_cases hu : H.degree u = 3
  · exact step u v huv hu
  · apply step v u huv.symm
    have := hlarge u v huv
    have := hbound u
    have := hbound v
    omega

/-- **Lemma 5.3.** A finite subcubic graph without a proper three-edge-colouring has
two distinct degree-three vertices, neither incident with a bridge. -/
theorem lemma_5_3 (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ x, G.degree x ≤ 3)
    (hn : ¬ G.lineGraph.Colorable 3) :
    ∃ x y, x ≠ y ∧
      (G.degree x = 3 ∧ ∀ z, G.Adj x z → ¬ G.IsBridge s(x, z)) ∧
      (G.degree y = 3 ∧ ∀ z, G.Adj y z → ¬ G.IsBridge s(y, z)) := by
  obtain ⟨H, hHG, hH, hmin⟩ := critical_subgraph G hn
  have hh x : H.degree x ≤ 3 := (degree_le_of_le hHG).trans (hdeg x)
  have hlarge x y (hxy : H.Adj x y) : 5 ≤ H.degree x + H.degree y := by
    by_contra! h
    obtain ⟨c⟩ := hmin x y hxy
    exact hH (colorable_of_small_sum hxy (by omega) c)
  have hb x y (hxy : H.Adj x y) : ¬ H.IsBridge s(x, y) := by
    intro hb
    obtain ⟨c⟩ := hmin x y hxy
    exact hH (colorable_of_bridge hxy hh hb c)
  obtain ⟨u, v, huv⟩ : ∃ u v, H.Adj u v := by
    by_contra! hempty
    apply hH
    refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
    intro e _ _
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h x y => exact False.elim (hempty x y (H.mem_edgeSet.mp he))
  obtain ⟨x, y, hxy, hx, hy⟩ := two_cubic hh hlarge huv
  have lift (x : V) (hx : H.degree x = 3) :
      G.degree x = 3 ∧ ∀ z, G.Adj x z → ¬ G.IsBridge s(x, z) := by
    have hl : H.degree x ≤ G.degree x := degree_le_of_le hHG
    have hg : G.degree x = 3 := by have := hdeg x; omega
    refine ⟨hg, fun z hz => ?_⟩
    have heq : H.neighborFinset x = G.neighborFinset x := by
      apply eq_of_subset_of_card_le
      · intro a ha
        exact (G.mem_neighborFinset x a).mpr (hHG ((H.mem_neighborFinset x a).mp ha))
      · rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hx, hg]
    have hhz : H.Adj x z := (H.mem_neighborFinset x z).mp (by
      rw [heq]
      exact (G.mem_neighborFinset x z).mpr hz)
    intro hbridge
    apply isBridge_iff.mp hbridge
    have hr := not_not.mp (mt isBridge_iff.mpr (hb x z hhz))
    exact Reachable.mono (fun a b hab => deleteEdges_adj.mpr
      ⟨hHG (deleteEdges_adj.mp hab).1, (deleteEdges_adj.mp hab).2⟩) hr
  exact ⟨x, y, hxy, lift x hx, lift y hy⟩

#print axioms lemma_5_3

end BryantHorsley
