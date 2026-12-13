module

public import Alspach.Bridge

@[expose] public section

namespace Alspach

open SimpleGraph

private theorem cycle_vertices {V : Type*} {G : SimpleGraph V} {v : V}
    {p : G.Walk v v} (hp : p.IsCycle) :
    ∃ l : List V, IsCycleList l ∧ (∀ x, x ∈ l ↔ x ∈ p.toSubgraph.verts) ∧
      ∀ (i : ℕ) (hi : i < l.length),
        G.Adj (getElem l i hi) (getElem l ((i+1)%l.length) (Nat.mod_lt _ (by omega))) := by
  let l := p.support.dropLast
  have hl : l.length = p.length := by simp [l, p.length_support]
  have h3 := hp.isCircuit.three_le_length
  have hget (i : ℕ) (hi : i < l.length) : getElem l i hi = p.getVert i := by
    rw [p.getVert_eq_support_getElem (by omega)]
    simp [l]
  refine ⟨l, ⟨hp.nodup_dropLast_support, by omega⟩, ?_, ?_⟩
  · intro x
    rw [p.mem_verts_toSubgraph]
    constructor
    · intro hx
      exact List.dropLast_subset p.support hx
    · intro hx
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hx
      have hi' : i ≤ p.length := by rw [p.length_support] at hi; omega
      rw [← p.getVert_eq_support_getElem hi'] at he
      by_cases h : i < p.length
      · rw [← he, ← hget i (by omega)]
        exact List.getElem_mem _
      · have he' : i = p.length := by omega
        rw [he', p.getVert_length] at he
        rw [← he, ← p.getVert_zero, ← hget 0 (by omega)]
        exact List.getElem_mem _
  · intro i hi
    rw [hget, hget, hl, succ_mod_eq (show i < p.length by omega)]
    have ha := p.adj_getVert_succ (show i < p.length by omega)
    split_ifs with hi'
    · rw [p.getVert_zero]
      rwa [hi', p.getVert_length] at ha
    · exact ha

private theorem orient_two_regular {V : Type*} [Finite V] {R : SimpleGraph V}
    (hR : R.IsCycles) (hN : ∀ v, (R.neighborSet v).Nonempty) :
    ∃ f : V ≃ V, (∀ v, R.Adj v (f v)) ∧ ∀ v, f (f v) ≠ v := by
  classical
  have walks (C : R.ConnectedComponent) : ∃ l : List V,
      IsCycleList l ∧ (∀ x, x ∈ l ↔ x ∈ C.supp) ∧
        ∀ (i : ℕ) (hi : i < l.length),
          R.Adj (getElem l i hi) (getElem l ((i+1)%l.length) (Nat.mod_lt _ (by omega))) := by
    obtain ⟨v, hv⟩ := C.nonempty_supp
    obtain ⟨p, hp, he⟩ := hR.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv (hN v)
    rw [← he]
    exact cycle_vertices hp
  choose l hl hm ha using walks
  let ix (C : R.ConnectedComponent) : Fin (l C).length ≃ C.supp :=
    Equiv.ofBijective (fun i => ⟨(l C).get i, (hm C _).1 (List.get_mem _ _)⟩) (by
      constructor
      · intro i j e
        apply Fin.ext
        exact nodup_getElem_inj (hl C).1 i.isLt j.isLt (congrArg Subtype.val e)
      · rintro ⟨v, hv⟩
        obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 ((hm C v).2 hv)
        exact ⟨⟨i, hi⟩, Subtype.ext he⟩)
  let next (C : R.ConnectedComponent) (i : Fin (l C).length) : Fin (l C).length :=
    ⟨(i.val+1) % (l C).length, Nat.mod_lt _ (by have := i.isLt; omega)⟩
  have hninj (C) : Function.Injective (next C) := by
    intro i j e
    have he := congrArg Fin.val e
    change (_+1) % _ = (_+1) % _ at he
    rw [succ_mod_eq i.isLt, succ_mod_eq j.isLt] at he
    apply Fin.ext
    split_ifs at he <;> have := i.isLt <;> have := j.isLt <;> omega
  have hntwo (C) (i : Fin (l C).length) : next C (next C i) ≠ i := by
    intro e
    have he := congrArg Fin.val e
    have h3 := (hl C).2
    have hi := i.isLt
    change (((i.val+1) % (l C).length)+1) % (l C).length = i.val at he
    rw [succ_mod_eq (next C i).isLt] at he
    change (if (i.val+1) % (l C).length + 1 = (l C).length then 0
      else (i.val+1) % (l C).length + 1) = i.val at he
    rw [succ_mod_eq hi] at he
    split_ifs at he <;> omega
  let f (v : V) : V :=
    let C := R.connectedComponentMk v
    ix C (next C ((ix C).symm ⟨v, rfl⟩))
  have hfC (v : V) : R.connectedComponentMk (f v) = R.connectedComponentMk v :=
    (ix _ (next _ ((ix _).symm ⟨v, rfl⟩))).property
  have hf_on (v : V) (C : R.ConnectedComponent) (h : R.connectedComponentMk v = C) :
      f v = (ix C (next C ((ix C).symm ⟨v, h⟩)) : V) := by
    subst C
    rfl
  have hf_at (C : R.ConnectedComponent) (i : Fin (l C).length) :
      f (ix C i : V) = (ix C (next C i) : V) := by
    have hv : R.connectedComponentMk (ix C i : V) = C := (ix C i).property
    rw [hf_on _ C hv, Equiv.symm_apply_apply]
  have hex (v : V) : ∃ i : Fin (l (R.connectedComponentMk v)).length,
      (ix _ i : V) = v := by
    exact ⟨(ix _).symm ⟨v, rfl⟩, congrArg Subtype.val ((ix _).apply_symm_apply ⟨v, rfl⟩)⟩
  have hinj : Function.Injective f := by
    intro v w h
    have hC : R.connectedComponentMk v = R.connectedComponentMk w := by rw [← hfC v, ← hfC w, h]
    obtain ⟨i, hi⟩ := hex v
    obtain ⟨j, hj⟩ := hex w
    revert i hi
    rw [hC]
    intro i hi
    have he := (congrArg f hi).trans (h.trans (congrArg f hj).symm)
    simp only [hf_at] at he
    have hij := hninj _ ((ix _).injective (Subtype.ext he))
    exact hi.symm.trans (by rw [hij]; exact hj)
  refine ⟨Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩, ?_, ?_⟩
  · intro v
    change R.Adj v (f v)
    obtain ⟨i, hi⟩ := hex v
    rw [← hi, hf_at]
    exact ha _ i.val i.isLt
  · intro v
    change f (f v) ≠ v
    obtain ⟨i, hi⟩ := hex v
    intro he
    have he' := (congrArg (fun x => f (f x)) hi).trans (he.trans hi.symm)
    change f (f ↑(ix _ i)) = ↑(ix _ i) at he'
    simp only [hf_at] at he'
    exact hntwo _ i ((ix _).injective (Subtype.ext he'))

/-- Join a graph on `V` to the single new vertex `none`. -/
def apexJoin {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | some x, some y => G.Adj x y
    | _, _ => True
  symm := ⟨by intro x y; cases x <;> cases y <;> first | exact G.adj_symm | exact id⟩
  loopless := ⟨by intro x; cases x <;> first | exact G.irrefl | exact id⟩

private theorem match_and_orient {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ∀ v, G.degree v = 3)
    {I : G.Subgraph} (hI : I.IsPerfectMatching) :
    ∃ (g : V → V) (f : V ≃ V), Function.Involutive g ∧
      (∀ x, G.Adj x (g x)) ∧ (∀ x, f (f x) ≠ x) ∧
      (∀ x, f x ≠ g x) ∧
      (∀ x y, G.Adj x y ↔ y = g x ∨ y = f x ∨ x = f y) := by
  classical
  have hmat := SimpleGraph.Subgraph.isPerfectMatching_iff.1 hI
  choose g hg hgu using hmat
  have hgg : Function.Involutive g := fun x => (hgu (g x) x (hg x).symm).symm
  have hmg : ∀ x y, I.Adj x y ↔ y = g x := fun x y =>
    ⟨hgu x y, fun he => he ▸ hg x⟩
  let R := G \ I.spanningCoe
  letI : DecidableRel R.Adj := Classical.decRel _
  have hradj (x y) : R.Adj x y ↔ G.Adj x y ∧ y ≠ g x := by
    rw [sdiff_adj, SimpleGraph.Subgraph.spanningCoe_adj, hmg]
  have hGg (x) : G.Adj x (g x) := I.adj_sub (hg x)
  have hrdeg (x) : R.degree x = 2 := by
    have hset : R.neighborFinset x = (G.neighborFinset x).erase (g x) := by
      ext y
      simp [hradj, and_comm]
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_erase_of_mem, card_neighborFinset_eq_degree, hG]
    simpa using hGg x
  have hrN (x) : (R.neighborSet x).Nonempty := by
    have he : 0 < R.degree x := by rw [hrdeg]; decide
    rw [← card_neighborFinset_eq_degree, Finset.card_pos] at he
    obtain ⟨y, hy⟩ := he
    exact ⟨y, by simpa using hy⟩
  have hrC : R.IsCycles := by
    intro x _
    rw [Set.ncard_eq_toFinset_card']
    exact hrdeg x
  obtain ⟨f, hfr, hftwo⟩ := orient_two_regular hrC hrN
  refine ⟨g, f, hgg, hGg, hftwo, fun x => (hradj x _).1 (hfr x) |>.2, ?_⟩
  intro x y
  have hin : R.Adj x (f.symm x) := by
    have h := (hfr (f.symm x)).symm
    simpa using h
  have hne : f x ≠ f.symm x := fun h => hftwo x (by rw [h, f.apply_symm_apply])
  have hset : R.neighborFinset x = {f x, f.symm x} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simpa using hfr x
      · simpa using hin
    · rw [Finset.card_pair hne, card_neighborFinset_eq_degree, hrdeg]
  have hr (y) : R.Adj x y ↔ y = f x ∨ x = f y := by
    have hz : y ∈ R.neighborFinset x ↔ y ∈ ({f x, f.symm x} : Finset V) := by rw [hset]
    simpa [Equiv.eq_symm_apply, eq_comm] using hz
  constructor
  · intro h
    by_cases he : y = g x
    · exact Or.inl he
    · exact Or.inr ((hr y).1 ((hradj x y).2 ⟨h, he⟩))
  · rintro (rfl | h | h)
    · exact hGg x
    · exact ((hradj x y).1 ((hr y).2 (Or.inl h))).1
    · exact ((hradj x y).1 ((hr y).2 (Or.inr h))).1

/-- V, Lemma 20 (5CycleTrick): the join of a cubic graph with a perfect matching
and a single new vertex decomposes into `|V|/2` five-cycles. -/
theorem fiveCycleTrick {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : ∀ v, G.degree v = 3) {I : G.Subgraph}
    (hI : I.IsPerfectMatching) : ∃ cs : List (List (Option V)),
      IsCycleDecomp (apexJoin G) cs ∧ cs.length = Fintype.card V / 2 ∧
        ∀ c ∈ cs, c.length = 5 := by
  classical
  obtain ⟨g, f, hg₂, hGg, hf₂, hfg, hadj⟩ := match_and_orient hG hI
  have hg0 (x : V) : x ≠ g x := (hGg x).ne
  have hf0 (x : V) : f x ≠ x := fun he => hf₂ x ((congrArg f he).trans he)
  let lab := Fintype.equivFin V
  let P := {x : V // lab x < lab (g x)}
  let a (b : P) (p : Bool) : V := if p then g b.val else b.val
  have own (x : V) : ∃ r : P × Bool, a r.1 r.2 = x := by
    rcases lt_or_gt_of_ne (fun h => hg0 x (lab.injective h)) with h | h
    · exact ⟨(⟨x, h⟩, false), rfl⟩
    · exact ⟨(⟨g x, by simpa only [hg₂ x] using h⟩, true), hg₂ x⟩
  have opposite {b c : P} (h : (b : V) = g c.val) : False := by
    have hb := b.property
    have hc := c.property
    rw [h, hg₂ c.val] at hb
    exact lt_asymm hb hc
  have hainj : Function.Injective (fun r : P × Bool => a r.1 r.2) := by
    rintro ⟨b,p⟩ ⟨c,q⟩ h
    cases p <;> cases q
    · exact Prod.ext (Subtype.ext h) rfl
    · exact False.elim (opposite h)
    · exact False.elim (opposite h.symm)
    · exact Prod.ext (Subtype.ext (hg₂.injective h)) rfl
  let ownE : P × Bool ≃ V := Equiv.ofBijective _ ⟨hainj, own⟩
  let reps : List P := (Finset.univ : Finset P).toList
  have hreps : reps.Nodup := Finset.nodup_toList _
  have hall (x : P) : x ∈ reps := by simp [reps]
  let C (b : P) : List (Option V) :=
    [none, some (f b.val), some b.val, some (g b.val), some (f (g b.val))]
  let A (x : V) : Sym2 (Option V) := s(none, some (f x))
  let B (x : V) : Sym2 (Option V) := s(some x, some (f x))
  let D (b : P) : Sym2 (Option V) := s(some b.val, some (g b.val))
  let J := (V ⊕ V) ⊕ P
  let edge : J → Sym2 (Option V) := Sum.elim (Sum.elim A B) D
  have hedge : Function.Injective edge := by
    intro u v h
    rcases u with (x|x)|x <;> rcases v with (y|y)|y <;>
      simp only [edge, Sum.elim_inl, Sum.elim_inr, A, B, D, Sym2.eq_iff,
        Option.some.injEq, reduceCtorEq, false_and, and_false, false_or, or_false, true_and] at h
    · have he := f.injective h
      subst y
      rfl
    · rcases h with ⟨rfl, _⟩ | ⟨h1, h2⟩
      · rfl
      · exact False.elim (hf₂ y ((congrArg f h1.symm).trans h2))
    · rcases h with ⟨rfl, h⟩ | ⟨h1, h2⟩
      · exact False.elim (hfg _ h)
      · exact False.elim (hfg x (h2.trans (by rw [h1, hg₂ y.val])))
    · rcases h with ⟨rfl, h⟩ | ⟨h1, h2⟩
      · exact False.elim (hfg _ h.symm)
      · exact False.elim (hfg y (h1.symm.trans (by rw [← h2, hg₂ x.val])))
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · have he : x = y := Subtype.ext h
        subst y
        rfl
      · exact False.elim (opposite h)
  let ids (b : P) : List J :=
    [.inl (.inl b.val), .inl (.inr b.val), .inr b,
      .inl (.inr (g b.val)), .inl (.inl (g b.val))]
  have hC (b : P) : IsCycleList (C b) := by
    have hbg := hg0 b.val
    have hff := (f.injective.ne hbg)
    have hcross : f (g b.val) ≠ b.val := by simpa only [hg₂ b.val] using hfg (g b.val)
    simp [IsCycleList, C, List.nodup_cons, hff, hbg, hfg, hf0, hcross, Ne.symm]
  have heC (b : P) : cycleEdges (C b) = (ids b).map edge := by
    change [s(none,some (f b.val)), s(some (f b.val),some b.val), s(some b.val,some (g b.val)),
      s(some (g b.val),some (f (g b.val))), s(some (f (g b.val)),none)] = _
    simp only [ids, List.map_cons, List.map_nil, edge, Sum.elim_inl, Sum.elim_inr, A, B, D]
    rw [show s(some (f b.val), some b.val) = s(some b.val, some (f b.val)) from Sym2.eq_swap,
      show s(some (f (g b.val)), (none : Option V)) = s(none, some (f (g b.val))) from Sym2.eq_swap]
  have hids (b c : P) (e : J) (hb : e ∈ ids b) (hc : e ∈ ids c) : b = c := by
    have same {y : V} (hy : y = b.val ∨ y = g b.val) (hz : y = c.val ∨ y = g c.val) : b = c := by
      obtain ⟨p, hp⟩ : ∃ p, a b p = y := by
        rcases hy with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q, a c q = y := by
        rcases hz with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      have he : (b,p) = (c,q) := hainj (a₁ := (b,p)) (a₂ := (c,q)) (hp.trans hq.symm)
      exact congrArg Prod.fst he
    have core {d : P} {z : V ⊕ V} (hz : (Sum.inl z : J) ∈ ids d) :
        z = .inl d.val ∨ z = .inr d.val ∨ z = .inr (g d.val) ∨ z = .inl (g d.val) := by
      simp only [ids, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with h | h | h | h | h
      · exact Or.inl (Sum.inl.inj h)
      · exact Or.inr (Or.inl (Sum.inl.inj h))
      · exact (Sum.inl_ne_inr h).elim
      · exact Or.inr (Or.inr (Or.inl (Sum.inl.inj h)))
      · exact Or.inr (Or.inr (Or.inr (Sum.inl.inj h)))
    have matching {d y : P} (hy : (Sum.inr y : J) ∈ ids d) : y = d := by
      simp only [ids, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h | h | h | h
      · exact (Sum.inr_ne_inl h).elim
      · exact (Sum.inr_ne_inl h).elim
      · exact Sum.inr.inj h
      · exact (Sum.inr_ne_inl h).elim
      · exact (Sum.inr_ne_inl h).elim
    rcases e with (y|y)|y
    · have left {d : P} (h : (Sum.inl (.inl y) : J) ∈ ids d) : y = d.val ∨ y = g d.val := by
        simpa [Sum.inl.injEq, Sum.inl_ne_inr] using core h
      exact same (left hb) (left hc)
    · have right {d : P} (h : (Sum.inl (.inr y) : J) ∈ ids d) : y = d.val ∨ y = g d.val := by
        simpa [Sum.inr.injEq, Sum.inr_ne_inl] using core h
      exact same (right hb) (right hc)
    · exact (matching hb).symm.trans (matching hc)
  let L := apexJoin G
  letI : DecidableRel L.Adj := Classical.decRel _
  have hEdge (e : J) : edge e ∈ L.edgeSet := by
    rcases e with (y|y)|y
    · trivial
    · exact (hadj y (f y)).2 (Or.inr (Or.inl rfl))
    · exact hGg y.val
  have hCovers (e : Sym2 (Option V)) (he : e ∈ L.edgeSet) : ∃ i, edge i = e := by
    induction e using Sym2.ind with
    | h x y =>
      cases x with
      | none =>
        cases y with
        | none => exact False.elim he
        | some y => exact ⟨.inl (.inl (f.symm y)), by simp [edge, A]⟩
      | some x =>
        cases y with
        | none => exact ⟨.inl (.inl (f.symm x)), by simp [edge, A, Sym2.eq_iff]⟩
        | some y =>
          rcases (hadj x y).1 he with rfl | rfl | h
          · rcases lt_or_gt_of_ne (fun h => hg0 x (lab.injective h)) with h | h
            · exact ⟨.inr ⟨x,h⟩, rfl⟩
            · exact ⟨.inr ⟨g x, by simpa only [hg₂ x] using h⟩,
                by simp [edge, D, hg₂ x]⟩
          · exact ⟨.inl (.inr x), rfl⟩
          · exact ⟨.inl (.inr y), by simp [edge, B, h, Sym2.eq_iff]⟩
  have hAllId (e : J) : ∃ b : P, e ∈ ids b := by
    rcases e with (y|y)|y
    · obtain ⟨⟨b, p⟩, he⟩ := own y
      refine ⟨b, ?_⟩
      cases p <;> simp [a] at he <;> simp [ids, ← he]
    · obtain ⟨⟨b, p⟩, he⟩ := own y
      refine ⟨b, ?_⟩
      cases p <;> simp [a] at he <;> simp [ids, ← he]
    · exact ⟨y, by simp [ids]⟩
  let cs := reps.map C
  have hflat : edgesOf cs = reps.flatMap (fun b => (ids b).map edge) := by
    simp [edgesOf, cs, List.flatMap_map, Function.comp_def, heC]
  refine ⟨cs, (isCycleDecomp_iff_isDecomp L cs).2 ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro c hc
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hc
      exact hC b
    · rw [hflat, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro b _
        rw [← heC]
        exact nodup_cycleEdges (hC b)
      · refine hreps.imp ?_
        intro b c hne e hb hc
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
        obtain ⟨j, hj, he⟩ := List.mem_map.1 hc
        have := hedge he
        subst j
        exact hne (hids b c i hi hj)
    · intro e he
      rw [hflat, List.mem_flatMap] at he
      obtain ⟨b, _, hb⟩ := he
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hb
      exact SimpleGraph.mem_edgeFinset.2 (hEdge i)
    · intro e he
      obtain ⟨i, rfl⟩ := hCovers e (SimpleGraph.mem_edgeFinset.1 he)
      obtain ⟨b, hb⟩ := hAllId i
      rw [hflat, List.mem_flatMap]
      exact ⟨b, hall b, List.mem_map.2 ⟨i, hb, rfl⟩⟩
  · have hcard := Fintype.card_congr ownE
    simp [Fintype.card_prod] at hcard
    simp [cs, reps]
    omega
  · intro c hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hc
    rfl

end Alspach
