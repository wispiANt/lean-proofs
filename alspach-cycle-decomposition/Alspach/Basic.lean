module

public import Alspach.Defs

@[expose] public section

/-!
# Cycle-decomposition API, first slice

* cycles: a vertex list `l` with `IsCycleList l` (from `Defs`); its edges `cycleEdges l`,
  read by index, distinct, never loops, one edge per vertex;
* `edgesOf cs`: all edges of a list of cycles, with multiplicity;
* `IsPacking E cs` / `IsDecomp E cs` for an edge set `E : Finset (Sym2 V)`, and `leave E cs`;
* `deg L v`: degree of `v` in an edge set (for leaves);
* disjoint union (`IsPacking.append`, `IsDecomp.append`);
* relabelling along an injection (`IsPacking.map`, `IsDecomp.map`);
* `completeEdges V` (`K_V`) and its relabelling along an equivalence;
* lengths: `sum (cs.map length) + |leave| = |E|`, so a decomposition's lengths sum to `|E|`.

All predicates are `Decidable`, so small instances close by `decide`.
-/

namespace Alspach

open Finset

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem isCycleList_iff {l : List V} : IsCycleList l ↔ l.Nodup ∧ 3 ≤ l.length := Iff.rfl

instance (l : List V) : Decidable (IsCycleList l) :=
  decidable_of_iff _ isCycleList_iff.symm

/-! ## Index arithmetic for the closing edge -/

theorem succ_mod_eq {i k : ℕ} (hi : i < k) :
    (i + 1) % k = if i + 1 = k then 0 else i + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem nodup_getElem_inj {l : List V} (h : l.Nodup) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (e : l[i] = l[j]) : i = j :=
  (h.getElem_inj_iff).1 e

/-! ## Edges of one cycle -/

@[simp] theorem length_cycleEdges (l : List V) : (cycleEdges l).length = l.length := by
  simp [cycleEdges]

theorem getElem_cycleEdges {l : List V} {i : ℕ} (hi : i < (cycleEdges l).length) :
    (cycleEdges l)[i] =
      s(l[i]'(by rw [length_cycleEdges] at hi; exact hi),
        l[(i + 1) % l.length]'(Nat.mod_lt _ (by rw [length_cycleEdges] at hi; omega))) := by
  simp [cycleEdges, List.getElem_zip, List.getElem_rotate]

theorem mem_cycleEdges {l : List V} {e : Sym2 V} :
    e ∈ cycleEdges l ↔ ∃ (i : ℕ) (hi : i < l.length),
      e = s(l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < l.length := by rw [length_cycleEdges] at hi; exact hi
    exact ⟨i, hi', getElem_cycleEdges hi⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < (cycleEdges l).length := by rw [length_cycleEdges]; exact hi
    exact ⟨i, hi', getElem_cycleEdges hi'⟩

/-- Both ends of an edge of `cycleEdges l` are vertices of `l`. -/
theorem mem_of_mem_cycleEdges {l : List V} {e : Sym2 V} {v : V} (he : e ∈ cycleEdges l)
    (hv : v ∈ e) : v ∈ l := by
  obtain ⟨i, hi, rfl⟩ := mem_cycleEdges.1 he
  rcases Sym2.mem_iff.1 hv with rfl | rfl
  · exact List.getElem_mem _
  · exact List.getElem_mem _

/-- A cycle has no loops. -/
theorem not_isDiag_of_mem_cycleEdges {l : List V} (hl : IsCycleList l) {e : Sym2 V}
    (he : e ∈ cycleEdges l) : ¬ e.IsDiag := by
  obtain ⟨hnd, h3⟩ := isCycleList_iff.1 hl
  obtain ⟨i, hi, rfl⟩ := mem_cycleEdges.1 he
  rw [Sym2.mk_isDiag_iff]
  intro h
  have e1 := nodup_getElem_inj hnd _ _ h
  rw [succ_mod_eq hi] at e1
  split_ifs at e1 <;> omega

/-- A cycle uses each of its edges once. -/
theorem nodup_cycleEdges {l : List V} (hl : IsCycleList l) : (cycleEdges l).Nodup := by
  obtain ⟨hnd, h3⟩ := isCycleList_iff.1 hl
  rw [List.nodup_iff_injective_get]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hab
  have hi' : i < l.length := by rw [length_cycleEdges] at hi; exact hi
  have hj' : j < l.length := by rw [length_cycleEdges] at hj; exact hj
  refine Fin.ext ?_
  show i = j
  simp only [List.get_eq_getElem, getElem_cycleEdges] at hab
  rcases Sym2.eq_iff.1 hab with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact nodup_getElem_inj hnd _ _ h1
  · have e1 := nodup_getElem_inj hnd _ _ h1
    have e2 := nodup_getElem_inj hnd _ _ h2
    rw [succ_mod_eq hj'] at e1
    rw [succ_mod_eq hi'] at e2
    split_ifs at e1 e2 <;> omega

theorem cycleEdges_map (f : V → W) (l : List V) :
    cycleEdges (l.map f) = (cycleEdges l).map (Sym2.map f) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [getElem_cycleEdges]

/-! ## Edges of a list of cycles -/

/-- All edges of the cycles `cs`, with multiplicity, as counted by `IsCycleDecomp`. -/
def edgesOf (cs : List (List V)) : List (Sym2 V) := cs.flatMap cycleEdges

theorem mem_edgesOf {cs : List (List V)} {e : Sym2 V} :
    e ∈ edgesOf cs ↔ ∃ c ∈ cs, e ∈ cycleEdges c := by
  simp [edgesOf]

@[simp] theorem edgesOf_nil : edgesOf ([] : List (List V)) = [] := rfl

theorem edgesOf_cons (c : List V) (cs : List (List V)) :
    edgesOf (c :: cs) = cycleEdges c ++ edgesOf cs := by
  simp [edgesOf]

theorem edgesOf_append (cs ds : List (List V)) :
    edgesOf (cs ++ ds) = edgesOf cs ++ edgesOf ds := by
  simp [edgesOf]

theorem edgesOf_map (f : V → W) (cs : List (List V)) :
    edgesOf (cs.map (List.map f)) = (edgesOf cs).map (Sym2.map f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, edgesOf_cons, edgesOf_cons, ih, cycleEdges_map,
      List.map_append]

/-- The number of edges of `cs`, with multiplicity, is the sum of the cycle lengths. -/
theorem length_edgesOf (cs : List (List V)) :
    (edgesOf cs).length = (cs.map List.length).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [edgesOf_cons, List.length_append, length_cycleEdges, ih, List.map_cons,
      List.sum_cons]

/-! ## Packings, decompositions, leaves -/

/-- `cs` is a packing of the edge set `E` with cycles: each entry is a cycle, no edge is used
twice, and every edge used lies in `E`. Its lengths are `cs.map List.length`. -/
structure IsPacking (E : Finset (Sym2 V)) (cs : List (List V)) : Prop where
  isCycle : ∀ c ∈ cs, IsCycleList c
  nodup : (edgesOf cs).Nodup
  subset : ∀ e ∈ edgesOf cs, e ∈ E

/-- `cs` is a decomposition of `E` into cycles: a packing that uses every edge of `E`. -/
structure IsDecomp (E : Finset (Sym2 V)) (cs : List (List V)) : Prop extends IsPacking E cs where
  cover : ∀ e ∈ E, e ∈ edgesOf cs

/-- The leave of a packing: the edges of `E` that no cycle uses. -/
def leave (E : Finset (Sym2 V)) (cs : List (List V)) : Finset (Sym2 V) :=
  E.filter (fun e => e ∉ edgesOf cs)

/-- The degree of `v` in an edge set (used for leaves, `deg_L`). -/
def deg (L : Finset (Sym2 V)) (v : V) : ℕ := (L.filter (fun e => v ∈ e)).card

variable {E E₁ E₂ : Finset (Sym2 V)} {cs cs₁ cs₂ : List (List V)}

theorem isPacking_iff :
    IsPacking E cs ↔
      (∀ c ∈ cs, IsCycleList c) ∧ (edgesOf cs).Nodup ∧ ∀ e ∈ edgesOf cs, e ∈ E :=
  ⟨fun h => ⟨h.isCycle, h.nodup, h.subset⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

theorem isDecomp_iff : IsDecomp E cs ↔ IsPacking E cs ∧ ∀ e ∈ E, e ∈ edgesOf cs :=
  ⟨fun h => ⟨h.toIsPacking, h.cover⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

instance : Decidable (IsPacking E cs) := decidable_of_iff _ isPacking_iff.symm

instance : Decidable (IsDecomp E cs) := decidable_of_iff _ isDecomp_iff.symm

theorem mem_leave {e : Sym2 V} : e ∈ leave E cs ↔ e ∈ E ∧ e ∉ edgesOf cs :=
  Finset.mem_filter

theorem leave_subset : leave E cs ⊆ E := Finset.filter_subset _ _

theorem isDecomp_iff_leave_eq_empty : IsDecomp E cs ↔ IsPacking E cs ∧ leave E cs = ∅ := by
  constructor
  · intro h
    refine ⟨h.toIsPacking, Finset.eq_empty_iff_forall_notMem.2 fun e he => ?_⟩
    exact (mem_leave.1 he).2 (h.cover e (mem_leave.1 he).1)
  · rintro ⟨h, hl⟩
    refine ⟨h, fun e he => ?_⟩
    by_contra hn
    have : e ∈ leave E cs := mem_leave.2 ⟨he, hn⟩
    rw [hl] at this
    simp at this

theorem IsPacking.length_le {c : List V} [Fintype V] (h : IsPacking E cs) (hc : c ∈ cs) :
    3 ≤ c.length ∧ c.length ≤ Fintype.card V :=
  ⟨(isCycleList_iff.1 (h.isCycle c hc)).2, (isCycleList_iff.1 (h.isCycle c hc)).1.length_le_card⟩

/-- Edge count of a packing: cycle lengths plus the leave make up `E`. -/
theorem IsPacking.sum_add_card_leave (h : IsPacking E cs) :
    (cs.map List.length).sum + (leave E cs).card = E.card := by
  rw [← length_edgesOf, ← List.toFinset_card_of_nodup h.nodup]
  have hf : (edgesOf cs).toFinset = E.filter (fun e => e ∈ edgesOf cs) := by
    ext e
    simp only [List.mem_toFinset, Finset.mem_filter]
    exact ⟨fun he => ⟨h.subset e he, he⟩, fun he => he.2⟩
  rw [hf, leave]
  exact Finset.card_filter_add_card_filter_not _

/-- The cycle lengths of a decomposition of `E` sum to `|E|`. -/
theorem IsDecomp.sum_length (h : IsDecomp E cs) : (cs.map List.length).sum = E.card := by
  have h1 := h.toIsPacking.sum_add_card_leave
  rw [(isDecomp_iff_leave_eq_empty.1 h).2, Finset.card_empty, add_zero] at h1
  exact h1

/-- The empty list packs anything and decomposes the empty edge set. -/
theorem isPacking_nil : IsPacking E [] :=
  ⟨by simp, List.nodup_nil, by simp⟩

theorem isDecomp_nil : IsDecomp (∅ : Finset (Sym2 V)) [] :=
  ⟨isPacking_nil, by simp⟩

/-- A single cycle decomposes its own edge set. -/
theorem isDecomp_single {c : List V} (hc : IsCycleList c) :
    IsDecomp (cycleEdges c).toFinset [c] := by
  have he : edgesOf [c] = cycleEdges c := by simp [edgesOf]
  refine ⟨⟨by simpa using hc, by rw [he]; exact nodup_cycleEdges hc, ?_⟩, ?_⟩
  · intro e h; rw [he] at h; exact List.mem_toFinset.2 h
  · intro e h; rw [he]; exact List.mem_toFinset.1 h

/-! ## Disjoint union -/

theorem IsPacking.append (h1 : IsPacking E₁ cs₁) (h2 : IsPacking E₂ cs₂)
    (hd : Disjoint E₁ E₂) : IsPacking (E₁ ∪ E₂) (cs₁ ++ cs₂) where
  isCycle := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact h1.isCycle c hc
    · exact h2.isCycle c hc
  nodup := by
    rw [edgesOf_append, List.nodup_append]
    refine ⟨h1.nodup, h2.nodup, ?_⟩
    intro a ha b hb hab
    subst hab
    exact Finset.disjoint_left.1 hd (h1.subset a ha) (h2.subset a hb)
  subset := by
    intro e he
    rw [edgesOf_append, List.mem_append] at he
    rcases he with he | he
    · exact Finset.mem_union_left _ (h1.subset e he)
    · exact Finset.mem_union_right _ (h2.subset e he)

theorem IsDecomp.append (h1 : IsDecomp E₁ cs₁) (h2 : IsDecomp E₂ cs₂) (hd : Disjoint E₁ E₂) :
    IsDecomp (E₁ ∪ E₂) (cs₁ ++ cs₂) := by
  refine ⟨h1.toIsPacking.append h2.toIsPacking hd, fun e he => ?_⟩
  rw [edgesOf_append, List.mem_append]
  rcases Finset.mem_union.1 he with he | he
  · exact Or.inl (h1.cover e he)
  · exact Or.inr (h2.cover e he)

theorem leave_append (h1 : IsPacking E₁ cs₁) (h2 : IsPacking E₂ cs₂) (hd : Disjoint E₁ E₂) :
    leave (E₁ ∪ E₂) (cs₁ ++ cs₂) = leave E₁ cs₁ ∪ leave E₂ cs₂ := by
  ext e
  simp only [mem_leave, Finset.mem_union, edgesOf_append, List.mem_append]
  constructor
  · rintro ⟨he | he, hn⟩
    · exact Or.inl ⟨he, fun h => hn (Or.inl h)⟩
    · exact Or.inr ⟨he, fun h => hn (Or.inr h)⟩
  · rintro (⟨he, hn⟩ | ⟨he, hn⟩)
    · refine ⟨Or.inl he, ?_⟩
      rintro (h | h)
      · exact hn h
      · exact Finset.disjoint_left.1 hd he (h2.subset e h)
    · refine ⟨Or.inr he, ?_⟩
      rintro (h | h)
      · exact Finset.disjoint_left.1 hd (h1.subset e h) he
      · exact hn h

theorem deg_union {L₁ L₂ : Finset (Sym2 V)} (h : Disjoint L₁ L₂) (v : V) :
    deg (L₁ ∪ L₂) v = deg L₁ v + deg L₂ v := by
  unfold deg
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

/-! ## Relabelling -/

theorem IsCycleList.map {l : List V} (hl : IsCycleList l) {f : V → W}
    (hf : Function.Injective f) : IsCycleList (l.map f) := by
  obtain ⟨h1, h2⟩ := isCycleList_iff.1 hl
  exact isCycleList_iff.2 ⟨List.Nodup.map hf h1, by rw [List.length_map]; exact h2⟩

theorem IsPacking.map (h : IsPacking E cs) {f : V → W} (hf : Function.Injective f) :
    IsPacking (E.image (Sym2.map f)) (cs.map (List.map f)) where
  isCycle := by
    intro c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    exact (h.isCycle c0 hc0).map hf
  nodup := by
    rw [edgesOf_map]
    exact List.Nodup.map (Sym2.map.injective hf) h.nodup
  subset := by
    intro e he
    rw [edgesOf_map, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    exact Finset.mem_image_of_mem _ (h.subset e0 he0)

theorem IsDecomp.map (h : IsDecomp E cs) {f : V → W} (hf : Function.Injective f) :
    IsDecomp (E.image (Sym2.map f)) (cs.map (List.map f)) := by
  refine ⟨h.toIsPacking.map hf, fun e he => ?_⟩
  obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
  rw [edgesOf_map]
  exact List.mem_map.2 ⟨e0, h.cover e0 he0, rfl⟩

@[simp] theorem map_length_map (f : V → W) (cs : List (List V)) :
    (cs.map (List.map f)).map List.length = cs.map List.length := by
  simp [Function.comp_def]

/-! ## Complete graphs -/

/-- `K_V`: every unordered pair of distinct vertices. -/
def completeEdges (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

@[simp] theorem mem_completeEdges [Fintype V] {e : Sym2 V} :
    e ∈ completeEdges V ↔ ¬ e.IsDiag := by
  simp [completeEdges]

theorem mem_completeEdges_iff [Fintype V] (e : Sym2 V) :
    e ∈ completeEdges V ↔ e ∈ (⊤ : SimpleGraph V).edgeSet := by
  rw [mem_completeEdges]
  induction e using Sym2.ind with
  | h x y => simp

theorem card_completeEdges [Fintype V] :
    (completeEdges V).card = (Fintype.card V).choose 2 := by
  rw [← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  congr 1
  ext e
  rw [SimpleGraph.mem_edgeFinset, ← mem_completeEdges_iff]

theorem completeEdges_image_equiv [Fintype V] [Fintype W] (f : V ≃ W) :
    (completeEdges V).image (Sym2.map f) = completeEdges W := by
  ext e
  simp only [Finset.mem_image, mem_completeEdges]
  constructor
  · rintro ⟨e', he', rfl⟩
    rwa [Sym2.isDiag_map f.injective]
  · intro he
    refine ⟨Sym2.map f.symm e, ?_, ?_⟩
    · rwa [Sym2.isDiag_map f.symm.injective]
    · rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id]
      rfl

/-- Relabel a decomposition of `K_V` along `V ≃ W` to a decomposition of `K_W`. -/
theorem IsDecomp.complete_equiv [Fintype V] [Fintype W] (h : IsDecomp (completeEdges V) cs)
    (f : V ≃ W) : IsDecomp (completeEdges W) (cs.map (List.map f)) := by
  have h' := h.map f.injective
  rwa [completeEdges_image_equiv] at h'

end Alspach
