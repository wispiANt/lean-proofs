module

public import Alspach.EvenDefs
public import Alspach.ChainComp

@[expose] public section

/-!
# Even order through one extra vertex: encoding `{F} ∪ P` as a cycle packing of `K_{V+∞}`

For `n` even an `(M)*`-packing of `K_n` is `{F, C₁, …, C_t}` with `F` a 1-factor
(`IsEvenPacking F P`). Add a vertex `∞` (`Option V`, `∞ = none`) and replace `F` by the triangles
`∞ a b` (`ab ∈ F`, `tri`): `enc F P = P ++ [tri e | e ∈ F]` packs `K_{V+∞}` and has the same leave
(`leave_enc`: `L ↦ up L`, the edge set read in `Option V`). The triangles cover the star at `∞`
and `F` exactly, so nothing about odd order is used by the odd-form lemmas that this file feeds.

Decoding (`decode`): if `R ++ X` packs `K_{V+∞}`, the cycles `X` avoid `∞`, every edge at `∞` is
used, and `R` has the lengths of `enc F P` and is equivalent to it on a set `S ∋ ∞`, then every
cycle of `R` through `∞` is paired with a triangle `∞ a b`, so it is a triangle itself. Its third
edges form a 1-factor `F'` (`newF`), the other cycles of `R` (reordered) have the lengths of `P`,
`{F'} ∪ (P' ++ X)` is an even packing on `V`, its leave is the leave of `R ++ X` read back, and
`{F', P'}` is equivalent to `{F, P}` on `S ∩ V` (`EvenEquivOn`, the 1-factors agree inside it).

Transfer of leave predicates through `up`: `deg_up_some`, `deg_up_none`, `oneComp_up`,
`nComp_up`, `isChain_of_up`.
-/

namespace Alspach

namespace EvEnc

open Finset

/-! ## Edge sets read in `Option V` -/

section Up

variable {V : Type*} [DecidableEq V]

/-- An edge set of `V` read in `Option V`. -/
def up (L : Finset (Sym2 V)) : Finset (Sym2 (Option V)) := L.image (Sym2.map some)

theorem map_some_inj : Function.Injective (Sym2.map (some : V → Option V)) :=
  Sym2.map.injective (Option.some_injective V)

theorem mem_up {L : Finset (Sym2 V)} {e : Sym2 V} : Sym2.map some e ∈ up L ↔ e ∈ L :=
  map_some_inj.mem_finset_image

theorem mem_up_iff {L : Finset (Sym2 V)} {e : Sym2 (Option V)} :
    e ∈ up L ↔ ∃ e₀ ∈ L, Sym2.map some e₀ = e := Finset.mem_image

theorem some_mem_map {e : Sym2 V} {a : V} : some a ∈ Sym2.map some e ↔ a ∈ e := by
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨b, hb, h⟩
    obtain rfl := Option.some_injective V h
    exact hb
  · intro h
    exact ⟨a, h, rfl⟩

theorem none_not_mem_map (e : Sym2 V) : (none : Option V) ∉ Sym2.map some e := by
  rw [Sym2.mem_map]
  rintro ⟨b, -, h⟩
  exact Option.some_ne_none b h

theorem none_not_mem_up {L : Finset (Sym2 V)} {e : Sym2 (Option V)} (he : e ∈ up L) :
    none ∉ e := by
  obtain ⟨e₀, -, rfl⟩ := mem_up_iff.1 he
  exact none_not_mem_map e₀

theorem exists_of_none_not_mem {e : Sym2 (Option V)} (h : none ∉ e) :
    ∃ e₀ : Sym2 V, Sym2.map some e₀ = e := by
  induction e using Sym2.ind with
  | h x y =>
    cases x with
    | none => exact absurd (Sym2.mem_mk_left _ _) h
    | some a =>
      cases y with
      | none => exact absurd (Sym2.mem_mk_right _ _) h
      | some b => exact ⟨s(a, b), rfl⟩

theorem map_some_mk (a b : V) : Sym2.map some s(a, b) = s(some a, some b) := rfl

theorem mem_map_edges {l : List (Sym2 V)} {e : Sym2 V} :
    Sym2.map some e ∈ l.map (Sym2.map some) ↔ e ∈ l := by
  constructor
  · intro h
    obtain ⟨e', he', h'⟩ := List.mem_map.1 h
    rwa [map_some_inj h'] at he'
  · intro h
    exact List.mem_map.2 ⟨e, h, rfl⟩

theorem some_mem_list {l : List V} {a : V} : some a ∈ l.map some ↔ a ∈ l := by
  constructor
  · intro h
    obtain ⟨b, hb, h'⟩ := List.mem_map.1 h
    obtain rfl := Option.some_injective V h'
    exact hb
  · intro h
    exact List.mem_map.2 ⟨a, h, rfl⟩

theorem none_not_mem_list (l : List V) : (none : Option V) ∉ l.map some := by
  intro h
  obtain ⟨b, -, h'⟩ := List.mem_map.1 h
  exact Option.some_ne_none b h'

theorem up_injective {L L' : Finset (Sym2 V)} (h : up L = up L') : L = L' := by
  ext e
  rw [← mem_up, h, mem_up]

theorem deg_up_some (L : Finset (Sym2 V)) (v : V) : deg (up L) (some v) = deg L v := by
  unfold deg
  have : (up L).filter (fun e => some v ∈ e) = (L.filter (fun e => v ∈ e)).image (Sym2.map some) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, up]
    constructor
    · rintro ⟨⟨e₀, h₀, rfl⟩, hv⟩
      exact ⟨e₀, ⟨h₀, some_mem_map.1 hv⟩, rfl⟩
    · rintro ⟨e₀, ⟨h₀, hv⟩, rfl⟩
      exact ⟨⟨e₀, h₀, rfl⟩, some_mem_map.2 hv⟩
  rw [this, Finset.card_image_of_injective _ map_some_inj]

theorem deg_up_none (L : Finset (Sym2 V)) : deg (up L) none = 0 := by
  unfold deg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  exact none_not_mem_up he

/-- The edges of `K` read back in `V`. -/
noncomputable def down (K : Finset (Sym2 (Option V))) : Finset (Sym2 V) :=
  K.preimage (Sym2.map some) (fun _ _ _ _ h => map_some_inj h)

theorem mem_down {K : Finset (Sym2 (Option V))} {e : Sym2 V} :
    e ∈ down K ↔ Sym2.map some e ∈ K := Finset.mem_preimage

theorem up_down {K : Finset (Sym2 (Option V))} (hK : ∀ e ∈ K, none ∉ e) : up (down K) = K := by
  ext e
  constructor
  · intro h
    obtain ⟨e₀, h₀, rfl⟩ := mem_up_iff.1 h
    exact mem_down.1 h₀
  · intro h
    obtain ⟨e₀, rfl⟩ := exists_of_none_not_mem (hK e h)
    exact mem_up.2 (mem_down.2 h)

theorem up_empty : up (∅ : Finset (Sym2 V)) = ∅ := Finset.image_empty _

theorem vsep_up {K M : Finset (Sym2 V)} : VSep (up K) (up M) ↔ VSep K M := by
  constructor
  · intro h e he f hf a hae haf
    exact h _ (mem_up.2 he) _ (mem_up.2 hf) (some a) (some_mem_map.2 hae) (some_mem_map.2 haf)
  · intro h e he f hf a hae haf
    obtain ⟨e₀, he₀, rfl⟩ := mem_up_iff.1 he
    obtain ⟨f₀, hf₀, rfl⟩ := mem_up_iff.1 hf
    cases a with
    | none => exact none_not_mem_map e₀ hae
    | some a => exact h e₀ he₀ f₀ hf₀ a (some_mem_map.1 hae) (some_mem_map.1 haf)

theorem oneComp_up {L : Finset (Sym2 V)} : OneComp (up L) ↔ OneComp L := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨?_, fun K M hKM hsep => ?_⟩
    · obtain ⟨e, he⟩ := hne
      obtain ⟨e₀, he₀, -⟩ := mem_up_iff.1 he
      exact ⟨e₀, he₀⟩
    · have h1 : up K ∪ up M = up L := by
        unfold up
        rw [← Finset.image_union, hKM]
      rcases h (up K) (up M) h1 (vsep_up.2 hsep) with h2 | h2
      · exact Or.inl (Finset.image_eq_empty.1 h2)
      · exact Or.inr (Finset.image_eq_empty.1 h2)
  · rintro ⟨hne, h⟩
    refine ⟨?_, fun K M hKM hsep => ?_⟩
    · obtain ⟨e, he⟩ := hne
      exact ⟨_, mem_up.2 he⟩
    · have hK : ∀ e ∈ K, none ∉ e := fun e he =>
        none_not_mem_up (hKM ▸ Finset.mem_union_left _ he)
      have hM : ∀ e ∈ M, none ∉ e := fun e he =>
        none_not_mem_up (hKM ▸ Finset.mem_union_right _ he)
      have h1 : down K ∪ down M = L := by
        ext e
        rw [Finset.mem_union, mem_down, mem_down, ← Finset.mem_union, hKM, mem_up]
      have hs : VSep (down K) (down M) := by
        rw [← vsep_up, up_down hK, up_down hM]
        exact hsep
      rcases h _ _ h1 hs with h2 | h2
      · left
        rw [← up_down hK, h2, up_empty]
      · right
        rw [← up_down hM, h2, up_empty]

theorem foldr_up (Ps : List (Finset (Sym2 V))) :
    up (Ps.foldr (· ∪ ·) ∅) = (Ps.map up).foldr (· ∪ ·) ∅ := by
  induction Ps with
  | nil => exact up_empty
  | cons P Ps ih =>
    rw [List.foldr_cons, List.map_cons, List.foldr_cons, ← ih]
    exact Finset.image_union _ _

theorem nComp_up {L : Finset (Sym2 V)} {k : ℕ} : NComp (up L) k ↔ NComp L k := by
  constructor
  · rintro ⟨Ps, hlen, hone, hpw, hL⟩
    have hsub : ∀ P ∈ Ps, ∀ e ∈ P, none ∉ e := fun P hP e he =>
      none_not_mem_up (hL ▸ mem_foldr_union.2 ⟨P, hP, he⟩)
    refine ⟨Ps.map down, by rw [List.length_map, hlen], ?_, ?_, ?_⟩
    · intro P hP
      obtain ⟨P', hP', rfl⟩ := List.mem_map.1 hP
      rw [← oneComp_up, up_down (hsub P' hP')]
      exact hone P' hP'
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {P Q} hP hQ h => ?_) hpw
      rw [← vsep_up, up_down (hsub P hP), up_down (hsub Q hQ)]
      exact h
    · ext e
      rw [mem_foldr_union, ← mem_up, hL, mem_foldr_union]
      constructor
      · rintro ⟨P, hP, he⟩
        exact ⟨down P, List.mem_map.2 ⟨P, hP, rfl⟩, mem_down.2 he⟩
      · rintro ⟨P, hP, he⟩
        obtain ⟨P', hP', rfl⟩ := List.mem_map.1 hP
        exact ⟨P', hP', mem_down.1 he⟩
  · rintro ⟨Ps, hlen, hone, hpw, hL⟩
    refine ⟨Ps.map up, by rw [List.length_map, hlen], ?_, ?_, ?_⟩
    · intro P hP
      obtain ⟨P', hP', rfl⟩ := List.mem_map.1 hP
      exact oneComp_up.2 (hone P' hP')
    · rw [List.pairwise_map]
      exact hpw.imp fun h => vsep_up.2 h
    · rw [hL, foldr_up]

/-! ### Lists of vertices -/

/-- Drop `∞`. -/
def pull (l : List (Option V)) : List V := l.filterMap id

theorem pull_map : ∀ l : List V, pull (l.map some) = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (pull_map l)

theorem map_pull : ∀ {l : List (Option V)}, (∀ a ∈ l, a ≠ none) → (pull l).map some = l
  | [], _ => rfl
  | none :: l, h => absurd rfl (h none List.mem_cons_self)
  | some a :: l, h => by
    show some a :: (pull l).map some = some a :: l
    rw [map_pull (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem map_pull' {l : List (Option V)} (h : none ∉ l) : (pull l).map some = l :=
  map_pull fun a ha hn => h (hn ▸ ha)

theorem isCycleList_of_map {l : List V} (h : IsCycleList (l.map some)) : IsCycleList l :=
  ⟨List.Nodup.of_map _ h.1, by simpa using h.2⟩

theorem cycs_map_some (A : List (List V)) : cycs (A.map (List.map some)) = up (cycs A) := by
  ext e
  rw [mem_cycs, mem_up_iff]
  constructor
  · rintro ⟨c, hc, he⟩
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    rw [cycleEdges_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
    exact ⟨e₀, mem_cycs.2 ⟨c₀, hc₀, he₀⟩, rfl⟩
  · rintro ⟨e₀, he₀, rfl⟩
    obtain ⟨c₀, hc₀, he⟩ := mem_cycs.1 he₀
    refine ⟨c₀.map some, List.mem_map.2 ⟨c₀, hc₀, rfl⟩, ?_⟩
    rw [cycleEdges_map]
    exact List.mem_map.2 ⟨e₀, he, rfl⟩

theorem isChainSeq_of_map {A : List (List V)} {x : List V}
    (h : IsChainSeq (A.map (List.map some)) (x.map some)) : IsChainSeq A x where
  two_le := by simpa using h.two_le
  isCycle c hc := isCycleList_of_map (h.isCycle (c.map some) (List.mem_map.2 ⟨c, hc, rfl⟩))
  length_x := by simpa using h.length_x
  meet i hi y := by
    have := h.meet i (by simpa using hi) (some y)
    simpa [some_mem_list] using this
  apart i j hj hij y hy := by
    have := h.apart i j (by simpa using hj) hij (some y) (by simpa [some_mem_list] using hy)
    simpa [some_mem_list] using this
  adj i hi := by
    have := h.adj i (by simpa using hi)
    simp only [List.getElem_map, cycs_map_some] at this
    exact (mem_up (e := s(x[i], x[i + 1]))).1 this

theorem exists_edge_of_mem {l : List V} (hl : IsCycleList l) {v : V} (hv : v ∈ l) :
    ∃ e ∈ cycleEdges l, v ∈ e := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  have hi' : i < (cycleEdges l).length := by rw [length_cycleEdges]; exact hi
  exact ⟨_, List.getElem_mem hi', by rw [getElem_cycleEdges hi']; exact Sym2.mem_mk_left _ _⟩

theorem isChain_of_up {L : Finset (Sym2 V)} {as : List ℕ} (h : IsChain (up L) as) :
    IsChain L as := by
  obtain ⟨A, x, hA, hlen, hL⟩ := h
  have hv : ∀ c ∈ A, ∀ a ∈ c, a ≠ none := by
    intro c hc a ha hn
    subst hn
    obtain ⟨e, he, hae⟩ := exists_edge_of_mem (hA.isCycle c hc) ha
    have : e ∈ up L := hL ▸ mem_cycs.2 ⟨c, hc, he⟩
    exact none_not_mem_up this hae
  have hx : ∀ a ∈ x, a ≠ none := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    have hi' : i + 1 < A.length := by have := hA.length_x; omega
    have hmem := ((hA.meet i hi' x[i]).2 rfl).1
    exact hv _ (List.getElem_mem _) _ hmem
  have hA0 : (A.map pull).map (List.map some) = A := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id A]
    exact List.map_congr_left fun c hc => map_pull (hv c hc)
  have hx0 : (pull x).map some = x := map_pull hx
  rw [← hA0, ← hx0] at hA
  refine ⟨A.map pull, pull x, isChainSeq_of_map hA, ?_, ?_⟩
  · rw [← hlen]
    conv_rhs => rw [← hA0]
    simp [List.map_map, Function.comp_def]
  · apply up_injective
    rw [hL, ← cycs_map_some, hA0]

end Up

/-! ## Triangles -/

section Tri

variable {W : Type*} [DecidableEq W]

theorem cycleEdges_three (a b c : W) : cycleEdges [a, b, c] = [s(a, b), s(b, c), s(c, a)] := by
  rw [cycleEdges_cons]
  rfl

/-- In a triangle any two distinct vertices are adjacent. -/
theorem tri_adj {l : List W} (hn : l.Nodup) (hl : l.length = 3) {a b : W} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) : s(a, b) ∈ cycleEdges l := by
  obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.1 hl
  rw [cycleEdges_three]
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha hb ⊢
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all [Sym2.eq_iff]

/-- A triangle has a third vertex. -/
theorem tri_third {l : List W} (hn : l.Nodup) (hl : l.length = 3) {a b : W} (ha : a ∈ l)
    (hb : b ∈ l) : ∃ d ∈ l, d ≠ a ∧ d ≠ b := by
  obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.1 hl
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha hb
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at hn
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first
    | exact ⟨p, by simp, by tauto, by tauto⟩
    | exact ⟨q, by simp, by tauto, by tauto⟩
    | exact ⟨r, by simp, by tauto, by tauto⟩
    | (exfalso; tauto)

/-- ... and only one. -/
theorem tri_third_unique {l : List W} (hl : l.length = 3) {a b d d' : W} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) (hd : d ∈ l) (hd' : d' ∈ l) (hda : d ≠ a) (hdb : d ≠ b)
    (hda' : d' ≠ a) (hdb' : d' ≠ b) : d = d' := by
  obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.1 hl
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha hb hd hd'
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl <;> simp_all

end Tri

/-! ### List facts -/

theorem nodup_flatMap_of {α β : Type*} {f : α → List β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, (f x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ a ∈ f x, a ∉ f y) → (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | x :: l, hl, h1, h2 => by
    rw [List.flatMap_cons, List.nodup_append]
    have hx : x ∉ l := (List.nodup_cons.1 hl).1
    refine ⟨h1 x List.mem_cons_self, nodup_flatMap_of (List.nodup_cons.1 hl).2
      (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      (fun y hy z hz => h2 y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)), ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨y, hy, hay⟩ := List.mem_flatMap.1 hb
    exact h2 x List.mem_cons_self y (List.mem_cons_of_mem _ hy) (fun h => hx (h ▸ hy)) a ha hay

theorem edgesOf_perm {W : Type*} [DecidableEq W] {A B : List (List W)} (h : A.Perm B) :
    (edgesOf A).Perm (edgesOf B) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih =>
    rw [edgesOf_cons, edgesOf_cons]
    exact ih.append_left _
  | swap x y l =>
    rw [edgesOf_cons, edgesOf_cons, edgesOf_cons, edgesOf_cons, ← List.append_assoc,
      ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Reorder `l` so that its image is a given permutation of `l.map f`. -/
theorem exists_perm_map_eq {α β : Type*} [DecidableEq α] (f : α → β) (m : List β) :
    ∀ l : List α, (l.map f).Perm m → ∃ l' : List α, l'.Perm l ∧ l'.map f = m := by
  induction m with
  | nil =>
    intro l h
    cases l with
    | nil => exact ⟨[], List.Perm.refl _, rfl⟩
    | cons a l => exact absurd h.eq_nil (by simp)
  | cons b m ih =>
    intro l h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (h.mem_iff.2 List.mem_cons_self)
    have h1 : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
    have h2 : (f a :: (l.erase a).map f).Perm (f a :: m) := (h1.map f).symm.trans h
    obtain ⟨l'', hl'', hm⟩ := ih _ h2.cons_inv
    exact ⟨a :: l'', (hl''.cons a).trans h1.symm, by rw [List.map_cons, hm]⟩

theorem forall₂_mem {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : List.Forall₂ (fun a b => R a b ∧ a ∈ l ∧ b ∈ l') l l' := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons ⟨hab, List.mem_cons_self, List.mem_cons_self⟩
      (ih.imp fun _ _ h' => ⟨h'.1, List.mem_cons_of_mem _ h'.2.1, List.mem_cons_of_mem _ h'.2.2⟩)

/-! ## The encoding -/

section Enc

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The triangle `∞ a b` of the edge `e = ab`. -/
noncomputable def tri (e : Sym2 V) : List (Option V) :=
  [none, some (Quot.out e).1, some (Quot.out e).2]

theorem tri_eq (e : Sym2 V) : ∃ p q, e = s(p, q) ∧ tri e = [none, some p, some q] :=
  ⟨_, _, (Quot.out_eq e).symm, rfl⟩

theorem mem_tri {e : Sym2 V} {x : Sym2 (Option V)} :
    x ∈ cycleEdges (tri e) ↔ x = Sym2.map some e ∨ ∃ a ∈ e, x = s(none, some a) := by
  obtain ⟨p, q, rfl, ht⟩ := tri_eq e
  rw [ht, cycleEdges_three]
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h)
    · exact Or.inr ⟨p, Sym2.mem_mk_left p q, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, Sym2.mem_mk_right p q, h.trans Sym2.eq_swap⟩
  · rintro (h | ⟨a, ha, h⟩)
    · exact Or.inr (Or.inl h)
    · rcases Sym2.mem_iff.1 ha with rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inr (h.trans Sym2.eq_swap))

theorem none_mem_tri (e : Sym2 V) : none ∈ tri e := List.mem_cons_self

theorem length_tri (e : Sym2 V) : (tri e).length = 3 := rfl

theorem tri_isCycle {e : Sym2 V} (he : ¬ e.IsDiag) : IsCycleList (tri e) := by
  obtain ⟨p, q, rfl, ht⟩ := tri_eq e
  have hpq : p ≠ q := fun h => he (Sym2.mk_isDiag_iff.2 h)
  rw [ht]
  refine ⟨?_, by simp⟩
  simp [hpq]

/-- `{F} ∪ P` as a cycle list on `Option V`: `P`, then the triangles `∞ a b`, `ab ∈ F`. -/
noncomputable def enc (F : Finset (Sym2 V)) (P : List (List V)) : List (List (Option V)) :=
  P.map (List.map some) ++ F.toList.map tri

variable {F : Finset (Sym2 V)} {P : List (List V)}

theorem mem_tris {c : List (Option V)} : c ∈ F.toList.map tri ↔ ∃ e ∈ F, tri e = c := by
  rw [List.mem_map]
  simp only [Finset.mem_toList]

theorem enc_none {c : List (Option V)} (hc : c ∈ enc F P) (hn : none ∈ c) :
    ∃ e ∈ F, tri e = c := by
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
    exact absurd hn (none_not_mem_list d)
  · exact mem_tris.1 hc

theorem mem_edgesOf_tris {x : Sym2 (Option V)} :
    x ∈ edgesOf (F.toList.map tri) ↔ ∃ e ∈ F, x ∈ cycleEdges (tri e) := by
  rw [mem_edgesOf]
  constructor
  · rintro ⟨c, hc, hx⟩
    obtain ⟨e, he, rfl⟩ := mem_tris.1 hc
    exact ⟨e, he, hx⟩
  · rintro ⟨e, he, hx⟩
    exact ⟨tri e, mem_tris.2 ⟨e, he, rfl⟩, hx⟩

theorem mem_edgesOf_enc (hF : IsOneFactor F) {x : Sym2 (Option V)} :
    x ∈ edgesOf (enc F P) ↔ (∃ e₀ ∈ edgesOf P, x = Sym2.map some e₀) ∨
      (∃ e ∈ F, x = Sym2.map some e) ∨ ∃ a : V, x = s(none, some a) := by
  rw [enc, edgesOf_append, List.mem_append, edgesOf_map, List.mem_map, mem_edgesOf_tris]
  constructor
  · rintro (⟨e₀, he₀, rfl⟩ | ⟨e, he, hx⟩)
    · exact Or.inl ⟨e₀, he₀, rfl⟩
    · rcases mem_tri.1 hx with h | ⟨a, -, h⟩
      · exact Or.inr (Or.inl ⟨e, he, h⟩)
      · exact Or.inr (Or.inr ⟨a, h⟩)
  · rintro (⟨e₀, he₀, rfl⟩ | ⟨e, he, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨e₀, he₀, rfl⟩
    · exact Or.inr ⟨e, he, mem_tri.2 (Or.inl rfl)⟩
    · exact Or.inr ⟨_, hF.mate_mem a, mem_tri.2 (Or.inr ⟨a, Sym2.mem_mk_left _ _, rfl⟩)⟩

theorem tri_inj {e e' : Sym2 V} (h : tri e = tri e') : e = e' := by
  have hx : Sym2.map some e ∈ cycleEdges (tri e') := by rw [← h]; exact mem_tri.2 (Or.inl rfl)
  rcases mem_tri.1 hx with h1 | ⟨a, -, h1⟩
  · exact map_some_inj h1
  · exact absurd (by rw [h1]; exact Sym2.mem_mk_left _ _) (none_not_mem_map e)

theorem enc_isCycle (hP : IsEvenPacking F P) : ∀ c ∈ enc F P, IsCycleList c := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact (hP.packing.isCycle d hd).map (Option.some_injective V)
  · obtain ⟨e, he, rfl⟩ := mem_tris.1 hc
    exact tri_isCycle (hP.oneFactor.1 e he)

theorem enc_packing (hP : IsEvenPacking F P) :
    IsPacking (completeEdges (Option V)) (enc F P) := by
  have hF := hP.oneFactor
  refine ⟨enc_isCycle hP, ?_, ?_⟩
  · rw [enc, edgesOf_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [edgesOf_map]
      exact List.Nodup.map map_some_inj hP.packing.nodup
    · unfold edgesOf
      refine nodup_flatMap_of (List.Nodup.map (fun _ _ h => tri_inj h) F.nodup_toList)
        (fun c hc => nodup_cycleEdges (enc_isCycle hP c (List.mem_append_right _ hc))) ?_
      intro c hc c' hc' hne x hx hx'
      obtain ⟨e, he, rfl⟩ := mem_tris.1 hc
      obtain ⟨e', he', rfl⟩ := mem_tris.1 hc'
      have hee : e ≠ e' := fun h => hne (by rw [h])
      rcases mem_tri.1 hx with h1 | ⟨a, ha, h1⟩ <;> rcases mem_tri.1 hx' with h2 | ⟨a', ha', h2⟩
      · exact hee (map_some_inj (h1.symm.trans h2))
      · exact none_not_mem_map e (by rw [← h1, h2]; exact Sym2.mem_mk_left _ _)
      · exact none_not_mem_map e' (by rw [← h2, h1]; exact Sym2.mem_mk_left _ _)
      · have : a = a' := Option.some_injective V (Sym2.congr_right.1 (h1.symm.trans h2))
        subst this
        exact hee (hF.unique he ha he' ha')
    · intro x hx y hy hxy
      subst hxy
      rw [edgesOf_map] at hx
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 hx
      obtain ⟨e, he, hx'⟩ := mem_edgesOf_tris.1 hy
      rcases mem_tri.1 hx' with h | ⟨a, -, h⟩
      · rw [map_some_inj h] at he₀
        exact hP.not_mem_oneFactor he₀ he
      · exact none_not_mem_map e₀ (by rw [h]; exact Sym2.mem_mk_left _ _)
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_edgesOf.1 hx
    rw [mem_completeEdges]
    exact not_isDiag_of_mem_cycleEdges (enc_isCycle hP c hc) hxc

/-- The encoding has the leave of `{F} ∪ P`. -/
theorem leave_enc (hP : IsEvenPacking F P) :
    leave (completeEdges (Option V)) (enc F P) = up (evenLeave F P) := by
  have hF := hP.oneFactor
  ext x
  rw [mem_leave, mem_completeEdges, mem_edgesOf_enc hF, mem_up_iff]
  constructor
  · rintro ⟨hd, hx⟩
    by_cases hn : none ∈ x
    · exfalso
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hn
      cases y with
      | none => exact hd (Sym2.mk_isDiag_iff.2 rfl)
      | some a => exact hx (Or.inr (Or.inr ⟨a, rfl⟩))
    · obtain ⟨e₀, rfl⟩ := exists_of_none_not_mem hn
      refine ⟨e₀, mem_evenLeave.2 ⟨fun h => hd ((Sym2.isDiag_map (Option.some_injective V)).2 h),
        fun h => hx (Or.inr (Or.inl ⟨e₀, h, rfl⟩)), fun h => hx (Or.inl ⟨e₀, h, rfl⟩)⟩, rfl⟩
  · rintro ⟨e₀, he₀, rfl⟩
    obtain ⟨hd, hF0, hP0⟩ := mem_evenLeave.1 he₀
    refine ⟨fun h => hd ((Sym2.isDiag_map (Option.some_injective V)).1 h), ?_⟩
    rintro (⟨e₁, he₁, h⟩ | ⟨e, he, h⟩ | ⟨a, h⟩)
    · rw [map_some_inj h] at hP0
      exact hP0 he₁
    · rw [map_some_inj h] at hF0
      exact hF0 he
    · exact none_not_mem_map e₀ (by rw [h]; exact Sym2.mem_mk_left _ _)

theorem enc_lengths :
    (enc F P).map List.length = P.map List.length ++ List.replicate F.card 3 := by
  rw [enc, List.map_append, List.map_map, List.map_map]
  congr 1
  · exact List.map_congr_left fun c _ => by simp
  · rw [List.eq_replicate_iff]
    refine ⟨by rw [List.length_map, Finset.length_toList], fun b hb => ?_⟩
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hb
    rfl

theorem card_up (L : Finset (Sym2 V)) : (up L).card = L.card :=
  Finset.card_image_of_injective _ map_some_inj

theorem leaveIn_enc (hP : IsEvenPacking F P) {U : Set V}
    (hU : ∀ e ∈ evenLeave F P, ∀ x ∈ e, x ∈ U) :
    ∀ e ∈ leave (completeEdges (Option V)) (enc F P), ∀ x ∈ e, x ∈ some '' U := by
  rw [leave_enc hP]
  intro e he x hx
  obtain ⟨e₀, he₀, rfl⟩ := mem_up_iff.1 he
  obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hx
  exact ⟨a, hU e₀ he₀ a ha, rfl⟩

/-! ## Decoding -/

/-- The cycles of `R` avoiding `∞`. -/
def offInf (R : List (List (Option V))) : List (List (Option V)) :=
  R.filter (fun c => decide (none ∉ c))

/-- The cycles of `R` through `∞`. -/
def onInf (R : List (List (Option V))) : List (List (Option V)) :=
  R.filter (fun c => decide (none ∈ c))

theorem mem_offInf {R : List (List (Option V))} {c : List (Option V)} :
    c ∈ offInf R ↔ c ∈ R ∧ none ∉ c := by
  simp [offInf]

theorem mem_onInf {R : List (List (Option V))} {c : List (Option V)} :
    c ∈ onInf R ↔ c ∈ R ∧ none ∈ c := by
  simp [onInf]

theorem perm_off_on (R : List (List (Option V))) : (offInf R ++ onInf R).Perm R := by
  have h := List.filter_append_perm (fun c : List (Option V) => decide (none ∉ c)) R
  have he : R.filter (fun c => !decide (none ∉ c)) = onInf R := by
    unfold onInf
    apply List.filter_congr
    intro c _
    simp
  rw [he] at h
  exact h

open Classical in
/-- The third edges of the cycles of `R` through `∞`. -/
noncomputable def newF (R : List (List (Option V))) : Finset (Sym2 V) :=
  (completeEdges V).filter (fun e => ∃ c ∈ R, none ∈ c ∧ Sym2.map some e ∈ cycleEdges c)

theorem mem_newF {R : List (List (Option V))} {e : Sym2 V} :
    e ∈ newF R ↔ ¬ e.IsDiag ∧ ∃ c ∈ R, none ∈ c ∧ Sym2.map some e ∈ cycleEdges c := by
  unfold newF
  rw [Finset.mem_filter, mem_completeEdges]

theorem meeting_map_some (S : Set (Option V)) (A : List (List V)) :
    meeting S (A.map (List.map some)) = (meeting (some ⁻¹' S) A).map (List.map some) := by
  unfold meeting
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro c _
  simp only [Function.comp_apply]
  refine decide_eq_decide.2 ⟨fun ⟨x, hx, hxS⟩ => ?_, fun ⟨x, hx, hxS⟩ => ⟨some x, ?_, hxS⟩⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact ⟨a, ha, hxS⟩
  · exact List.mem_map.2 ⟨x, hx, rfl⟩

theorem filter_meeting (S : Set (Option V)) (p : List (Option V) → Bool)
    (l : List (List (Option V))) : (meeting S l).filter p = meeting S (l.filter p) := by
  unfold meeting
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro x _
  exact Bool.and_comm _ _

theorem meeting_filter_none {S : Set (Option V)} (hS : none ∈ S) (l : List (List (Option V))) :
    (meeting S l).filter (fun c => decide (none ∈ c)) = l.filter (fun c => decide (none ∈ c)) := by
  unfold meeting
  rw [List.filter_filter]
  apply List.filter_congr
  intro c _
  by_cases h : none ∈ c
  · have h' : ∃ x ∈ c, x ∈ S := ⟨none, h, hS⟩
    simp [h, h']
  · simp [h]

theorem cycAgree_of_map {S : Set (Option V)} {c d : List V}
    (h : CycAgreeOn S (c.map some) (d.map some)) : CycAgreeOn (some ⁻¹' S) c d := by
  refine ⟨by simpa using h.1, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · have := h.2.1 (some x) hx
    rwa [some_mem_list, some_mem_list] at this
  · have := h.2.2 (some x) hx (some y) hy (fun h' => hxy (Option.some_injective V h'))
    rw [cycleEdges_map, cycleEdges_map] at this
    exact (mem_map_edges (e := s(x, y))).symm.trans (this.trans (mem_map_edges (e := s(x, y))))

theorem pull_map_map (A : List (List V)) : (A.map (List.map some)).map pull = A := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id A]
  exact List.map_congr_left fun c _ => pull_map c

variable {R X : List (List (Option V))} {S : Set (Option V)}

theorem partner_left (hE : EquivOn S (enc F P) R) (hS : none ∈ S) {c : List (Option V)}
    (hc : c ∈ R) (hn : none ∈ c) : ∃ d ∈ enc F P, CycAgreeOn S d c := by
  obtain ⟨Q, Q', hQ, hQ', h2⟩ := hE
  have hcQ' : c ∈ Q' := hQ'.mem_iff.2 (mem_meeting.2 ⟨hc, none, hn, hS⟩)
  obtain ⟨d, hd, hdc⟩ := forall₂_exists_mem (forall₂_symm' (fun _ _ h => h.symm) h2) hcQ'
  exact ⟨d, (mem_meeting.1 (hQ.mem_iff.1 hd)).1, hdc.symm⟩

theorem partner_right (hE : EquivOn S (enc F P) R) (hS : none ∈ S) {d : List (Option V)}
    (hd : d ∈ enc F P) (hn : none ∈ d) : ∃ c ∈ R, CycAgreeOn S d c := by
  obtain ⟨Q, Q', hQ, hQ', h2⟩ := hE
  have hdQ : d ∈ Q := hQ.mem_iff.2 (mem_meeting.2 ⟨hd, none, hn, hS⟩)
  obtain ⟨c, hc, hdc⟩ := forall₂_exists_mem h2 hdQ
  exact ⟨c, (mem_meeting.1 (hQ'.mem_iff.1 hc)).1, hdc⟩

/-- **Decoding.** `R ++ X` packs `K_{V+∞}`, `X` avoids `∞`, every edge at `∞` is used, and `R` has
the lengths of `enc F P` and is equivalent to it on `S ∋ ∞`. Then the third edges `newF R` of the
cycles of `R` through `∞` form a 1-factor, the other cycles of `R`, read in `V` and reordered
(`P'`), have the lengths of `P`, `{newF R} ∪ (P' ++ X)` is an even packing whose leave is the
leave of `R ++ X`, and `{newF R} ∪ P'` is equivalent to `{F} ∪ P` on `S ∩ V`. -/
theorem decode (hP : IsEvenPacking F P) (hRX : IsPacking (completeEdges (Option V)) (R ++ X))
    (hX : ∀ c ∈ X, none ∉ c) (hcov : ∀ a : V, s(none, some a) ∈ edgesOf (R ++ X))
    (hE : EquivOn S (enc F P) R) (hS : none ∈ S)
    (hl : R.map List.length = (enc F P).map List.length) :
    ∃ P' : List (List V), IsOneFactor (newF R) ∧
      IsPacking (completeEdges V \ newF R) (P' ++ X.map pull) ∧
      P'.map List.length = P.map List.length ∧
      EvenEquivOn (some ⁻¹' S) F P (newF R) P' ∧
      ∀ e : Sym2 V, e ∈ evenLeave (newF R) (P' ++ X.map pull) ↔
        Sym2.map some e ∈ leave (completeEdges (Option V)) (R ++ X) := by
  have hRnd : (edgesOf R).Nodup :=
    List.Nodup.of_append_left (by rw [← edgesOf_append]; exact hRX.nodup)
  have hRcyc : ∀ c ∈ R, IsCycleList c := fun c hc => hRX.isCycle c (List.mem_append_left _ hc)
  -- cycles through `∞` are triangles: each is paired with a triangle of `enc`
  have hlen3 : ∀ c ∈ R, none ∈ c → c.length = 3 := by
    intro c hc hn
    obtain ⟨d, hd, hdc⟩ := partner_left hE hS hc hn
    obtain ⟨e, -, rfl⟩ := enc_none hd ((hdc.2.1 none hS).2 hn)
    exact hdc.1.symm.trans (length_tri e)
  have hcovR : ∀ a : V, ∃ c ∈ R, s(none, some a) ∈ cycleEdges c := by
    intro a
    obtain ⟨c, hc, hac⟩ := mem_edgesOf.1 (hcov a)
    rcases List.mem_append.1 hc with hc | hc
    · exact ⟨c, hc, hac⟩
    · exact absurd (mem_of_mem_cycleEdges hac (Sym2.mem_mk_left _ _)) (hX c hc)
  have hshare : ∀ {c c' : List (Option V)}, c ∈ R → c' ∈ R → ∀ {x : Sym2 (Option V)},
      x ∈ cycleEdges c → x ∈ cycleEdges c' → c = c' := fun hc hc' _ hx hx' =>
    flatMap_unique (l := R) (f := cycleEdges) hRnd hc hc' hx hx'
  -- (1) `newF R` is a 1-factor
  have hF' : IsOneFactor (newF R) := by
    refine ⟨fun e he => (mem_newF.1 he).1, fun v => ?_⟩
    obtain ⟨c, hc, hvc⟩ := hcovR v
    have hnc : none ∈ c := mem_of_mem_cycleEdges hvc (Sym2.mem_mk_left _ _)
    have hvc' : some v ∈ c := mem_of_mem_cycleEdges hvc (Sym2.mem_mk_right _ _)
    have h3 := hlen3 c hc hnc
    have hnd := (hRcyc c hc).1
    obtain ⟨w, hw, hwn, hwv⟩ := tri_third hnd h3 hnc hvc'
    cases w with
    | none => exact absurd rfl hwn
    | some w =>
      have hvw : v ≠ w := fun h => hwv (by rw [h])
      refine ⟨s(v, w), ⟨mem_newF.2 ⟨fun h => hvw (Sym2.mk_isDiag_iff.1 h), c, hc, hnc,
        tri_adj hnd h3 hvc' hw (fun h => hvw (Option.some_injective V h))⟩,
        Sym2.mem_mk_left _ _⟩, ?_⟩
      rintro e' ⟨he', hve'⟩
      obtain ⟨hd', c', hc', hnc', hec'⟩ := mem_newF.1 he'
      obtain ⟨w', rfl⟩ := Sym2.mem_iff_exists.1 hve'
      have hvw' : v ≠ w' := fun h => hd' (Sym2.mk_isDiag_iff.2 h)
      have hv' : some v ∈ c' :=
        mem_of_mem_cycleEdges hec' (some_mem_map.2 (Sym2.mem_mk_left v w'))
      have hw' : some w' ∈ c' :=
        mem_of_mem_cycleEdges hec' (some_mem_map.2 (Sym2.mem_mk_right v w'))
      have h3' := hlen3 c' hc' hnc'
      have hcc : c' = c := hshare hc' hc (tri_adj (hRcyc c' hc').1 h3' hnc' hv' (by simp))
        (tri_adj hnd h3 hnc hvc' (by simp))
      subst hcc
      have : some w' = some w := tri_third_unique h3 hnc hvc' (by simp) hw' hw (by simp)
        (fun h => hvw' (Option.some_injective V h).symm) (by simp)
        (fun h => hvw (Option.some_injective V h).symm)
      rw [Option.some_injective V this]
  -- (2) the cycles off `∞`, read in `V`
  have hK0 : ((offInf R).map pull).map (List.map some) = offInf R := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (offInf R)]
    exact List.map_congr_left fun c hc => map_pull' (mem_offInf.1 hc).2
  -- (3) lengths: as many cycles through `∞` as triangles
  obtain ⟨Q, Q', hQ, hQ', h2⟩ := hE
  have hp : ∀ a b, CycAgreeOn S a b →
      (fun c : List (Option V) => decide (none ∈ c)) a = (fun c => decide (none ∈ c)) b :=
    fun a b h => decide_eq_decide.2 (h.2.1 none hS)
  have h2N := forall₂_filter' hp h2
  have hNlen : (onInf R).length = F.card := by
    have e1 := (hQ.filter (fun c : List (Option V) => decide (none ∈ c))).length_eq
    have e2 := (hQ'.filter (fun c : List (Option V) => decide (none ∈ c))).length_eq
    rw [meeting_filter_none hS] at e1 e2
    have e3 : (enc F P).filter (fun c => decide (none ∈ c)) = F.toList.map tri := by
      rw [enc, List.filter_append, List.filter_eq_nil_iff.2, List.filter_eq_self.2,
        List.nil_append]
      · intro c hc
        obtain ⟨e, -, rfl⟩ := mem_tris.1 hc
        exact decide_eq_true (none_mem_tri e)
      · intro c hc
        obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
        simpa using none_not_mem_list d
    rw [e3, List.length_map, Finset.length_toList] at e1
    unfold onInf
    rw [← e2, ← h2N.length_eq, e1]
  have hN3 : (onInf R).map List.length = List.replicate F.card 3 := by
    refine List.eq_replicate_iff.2 ⟨by rw [List.length_map, hNlen], fun b hb => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact hlen3 c (mem_onInf.1 hc).1 (mem_onInf.1 hc).2
  have hperm : ((offInf R).map List.length).Perm (P.map List.length) := by
    have h := (perm_off_on R).map List.length
    rw [List.map_append, hN3, hl, enc_lengths] at h
    exact (List.perm_append_right_iff _).1 h
  have hP0len : ((offInf R).map pull).map List.length = (offInf R).map List.length := by
    conv_rhs => rw [← hK0]
    simp [List.map_map, Function.comp_def]
  obtain ⟨P', hP', hP'len⟩ := exists_perm_map_eq List.length (P.map List.length)
    ((offInf R).map pull) (by rw [hP0len]; exact hperm)
  -- (4) the packing on `V`
  have hT : (P'.map (List.map some) ++ X).Perm (offInf R ++ X) := by
    refine List.Perm.append_right _ ?_
    rw [← hK0]
    exact hP'.map _
  have hTN : ((P'.map (List.map some) ++ X) ++ onInf R).Perm (R ++ X) := by
    refine (hT.append_right _).trans ?_
    rw [List.append_assoc]
    refine ((List.perm_append_comm).append_left _).trans ?_
    rw [← List.append_assoc]
    exact (perm_off_on R).append_right _
  have hXp : (X.map pull).map (List.map some) = X := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id X]
    exact List.map_congr_left fun c hc => map_pull' (hX c hc)
  have hTmap : (P' ++ X.map pull).map (List.map some) = P'.map (List.map some) ++ X := by
    rw [List.map_append, hXp]
  have hTNnd : (edgesOf (P'.map (List.map some) ++ X) ++ edgesOf (onInf R)).Nodup := by
    rw [← edgesOf_append]
    exact (edgesOf_perm hTN).nodup_iff.2 hRX.nodup
  have hcycV : ∀ c ∈ P' ++ X.map pull, IsCycleList c := by
    intro c hc
    have hm : c.map some ∈ R ++ X := by
      refine hTN.mem_iff.1 (List.mem_append_left _ ?_)
      rw [← hTmap]
      exact List.mem_map.2 ⟨c, hc, rfl⟩
    exact isCycleList_of_map (hRX.isCycle _ hm)
  have hmapE : ∀ e : Sym2 V, Sym2.map some e ∈ edgesOf (P'.map (List.map some) ++ X) ↔
      e ∈ edgesOf (P' ++ X.map pull) := by
    intro e
    rw [← hTmap, edgesOf_map]
    exact mem_map_edges
  have honE : ∀ e : Sym2 V, ¬ e.IsDiag →
      (Sym2.map some e ∈ edgesOf (onInf R) ↔ e ∈ newF R) := by
    intro e hd
    rw [mem_edgesOf, mem_newF]
    constructor
    · rintro ⟨c, hc, he⟩
      exact ⟨hd, c, (mem_onInf.1 hc).1, (mem_onInf.1 hc).2, he⟩
    · rintro ⟨-, c, hc, hn, he⟩
      exact ⟨c, mem_onInf.2 ⟨hc, hn⟩, he⟩
  have hpack : IsPacking (completeEdges V \ newF R) (P' ++ X.map pull) := by
    refine ⟨hcycV, ?_, ?_⟩
    · refine List.Nodup.of_map (Sym2.map some) ?_
      rw [← edgesOf_map, hTmap]
      exact List.Nodup.of_append_left hTNnd
    · intro e he
      obtain ⟨c, hc, hec⟩ := mem_edgesOf.1 he
      have hd := not_isDiag_of_mem_cycleEdges (hcycV c hc) hec
      refine Finset.mem_sdiff.2 ⟨mem_completeEdges.2 hd, fun hF => ?_⟩
      exact List.disjoint_of_nodup_append hTNnd ((hmapE e).2 he) ((honE e hd).2 hF)
  -- (5) equivalence on `S ∩ V`
  have hEq : EvenEquivOn (some ⁻¹' S) F P (newF R) P' := by
    refine ⟨?_, ?_⟩
    · have hq : ∀ a b, CycAgreeOn S a b →
          (fun c : List (Option V) => decide (none ∉ c)) a = (fun c => decide (none ∉ c)) b :=
        fun a b h => decide_eq_decide.2 (not_congr (h.2.1 none hS))
      have h2K := forall₂_filter' hq h2
      have hL1 : (Q.filter (fun c => decide (none ∉ c))).Perm
          ((meeting (some ⁻¹' S) P).map (List.map some)) := by
        refine (hQ.filter _).trans ?_
        rw [enc, meeting_append, List.filter_append, List.filter_eq_self.2,
          List.filter_eq_nil_iff.2, List.append_nil, meeting_map_some]
        · intro c hc
          obtain ⟨e, -, rfl⟩ := mem_tris.1 (mem_meeting.1 hc).1
          simpa using none_mem_tri e
        · intro c hc
          obtain ⟨d, -, rfl⟩ := List.mem_map.1 (mem_meeting.1 hc).1
          simpa using none_not_mem_list d
      have hL2 : (Q'.filter (fun c => decide (none ∉ c))).Perm
          ((meeting (some ⁻¹' S) ((offInf R).map pull)).map (List.map some)) := by
        refine (hQ'.filter _).trans ?_
        rw [filter_meeting, ← meeting_map_some, hK0]
        rfl
      have hP0 : EquivOn (some ⁻¹' S) P ((offInf R).map pull) := by
        refine ⟨(Q.filter (fun c => decide (none ∉ c))).map pull,
          (Q'.filter (fun c => decide (none ∉ c))).map pull, ?_, ?_, ?_⟩
        · rw [← pull_map_map (meeting (some ⁻¹' S) P)]
          exact hL1.map pull
        · rw [← pull_map_map (meeting (some ⁻¹' S) ((offInf R).map pull))]
          exact hL2.map pull
        · refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 ?_)
          refine (forall₂_mem h2K).imp fun a b h => ?_
          obtain ⟨hab, ha, hb⟩ := h
          have ha' : none ∉ a := by simpa using (List.mem_filter.1 ha).2
          have hb' : none ∉ b := by simpa using (List.mem_filter.1 hb).2
          have hab' := hab
          rw [← map_pull' ha', ← map_pull' hb'] at hab'
          exact cycAgree_of_map hab'
      obtain ⟨M1, M2, p1, p2, f2⟩ := hP0
      exact ⟨M1, M2, p1, p2.trans (by unfold meeting; exact (hP'.filter _).symm), f2⟩
    · intro x hx y hy hxy
      have hxy' : some x ≠ some y := fun h => hxy (Option.some_injective V h)
      constructor
      · intro he
        obtain ⟨c, hc, hdc⟩ := partner_right ⟨Q, Q', hQ, hQ', h2⟩ hS (d := tri s(x, y))
          (List.mem_append_right _ (mem_tris.2 ⟨_, he, rfl⟩)) (none_mem_tri _)
        have hnc : none ∈ c := (hdc.2.1 none hS).1 (none_mem_tri _)
        refine mem_newF.2 ⟨fun h => hxy (Sym2.mk_isDiag_iff.1 h), c, hc, hnc, ?_⟩
        exact (hdc.2.2 (some x) hx (some y) hy hxy').1 (mem_tri.2 (Or.inl rfl))
      · intro he
        obtain ⟨-, c, hc, hnc, hec⟩ := mem_newF.1 he
        obtain ⟨d, hd, hdc⟩ := partner_left ⟨Q, Q', hQ, hQ', h2⟩ hS hc hnc
        obtain ⟨e, heF, rfl⟩ := enc_none hd ((hdc.2.1 none hS).2 hnc)
        have := (hdc.2.2 (some x) hx (some y) hy hxy').2 hec
        rcases mem_tri.1 this with h | ⟨a, -, h⟩
        · have h' : Sym2.map some s(x, y) = Sym2.map some e := h
          rw [map_some_inj h']
          exact heF
        · exfalso
          have hn : (none : Option V) ∈ s(some x, some y) := by
            rw [h]; exact Sym2.mem_mk_left _ _
          simp at hn
  -- (6) the leave
  refine ⟨P', hF', hpack, hP'len, hEq, fun e => ?_⟩
  rw [mem_evenLeave, mem_leave, mem_completeEdges, Sym2.isDiag_map (Option.some_injective V),
    ← (edgesOf_perm hTN).mem_iff,
    edgesOf_append (P'.map (List.map some) ++ X) (onInf R), List.mem_append, hmapE]
  constructor
  · rintro ⟨hd, hF, hE'⟩
    refine ⟨hd, ?_⟩
    rintro (h | h)
    · exact hE' h
    · exact hF ((honE e hd).1 h)
  · rintro ⟨hd, h⟩
    exact ⟨hd, fun hF => h (Or.inr ((honE e hd).2 hF)), fun hE' => h (Or.inl hE')⟩

/-! ## From the odd `U`-local form to the even one -/

/-- An `(M, m₁, m₂)*`-decomposition from `{F} ∪ P`, even order, equivalent to it off `U`, new
cycles in `U` (V Lemmas 26, 27 for `n` even). -/
def EvenDecLoc (U : Set V) (F : Finset (Sym2 V)) (P : List (List V)) (m₁ m₂ : ℕ) : Prop :=
  ∃ (F' : Finset (Sym2 V)) (Q : List (List V)) (D₁ D₂ : List V),
    IsEvenDecomp F' (Q ++ [D₁, D₂]) ∧ Q.map List.length = P.map List.length ∧
    D₁.length = m₁ ∧ D₂.length = m₂ ∧ (∀ x ∈ D₁, x ∈ U) ∧ (∀ x ∈ D₂, x ∈ U) ∧
    EvenEquivOn Uᶜ F P F' Q

/-- The odd `U`-local decomposition of `enc F P` (with `∞ ∉ U`) decodes to the even one. The
hypothesis is `DecLoc (some '' U) (enc F P) m₁ m₂` unfolded. -/
theorem evenDecLoc_of_enc (U : Set V) (hP : IsEvenPacking F P) {m₁ m₂ : ℕ}
    (h : ∃ (Q : List (List (Option V))) (D₁ D₂ : List (Option V)),
      IsDecomp (completeEdges (Option V)) (Q ++ [D₁, D₂]) ∧
      Q.map List.length = (enc F P).map List.length ∧ D₁.length = m₁ ∧ D₂.length = m₂ ∧
      (∀ x ∈ D₁, x ∈ some '' U) ∧ (∀ x ∈ D₂, x ∈ some '' U) ∧
      EquivOn (some '' U)ᶜ (enc F P) Q) :
    EvenDecLoc U F P m₁ m₂ := by
  obtain ⟨Q, D₁, D₂, hdec, hl, h1, h2, hD1, hD2, hE⟩ := h
  have hn1 : ∀ x ∈ D₁, x ≠ none := fun x hx => by
    obtain ⟨a, -, rfl⟩ := hD1 x hx
    exact Option.some_ne_none a
  have hn2 : ∀ x ∈ D₂, x ≠ none := fun x hx => by
    obtain ⟨a, -, rfl⟩ := hD2 x hx
    exact Option.some_ne_none a
  have hX : ∀ c ∈ [D₁, D₂], none ∉ c := by
    intro c hc hnc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hn1 none hnc rfl
    · rcases List.mem_singleton.1 hc with rfl
      exact hn2 none hnc rfl
  have hcov : ∀ a : V, s(none, some a) ∈ edgesOf (Q ++ [D₁, D₂]) := fun a =>
    hdec.cover _ (mem_completeEdges.2 (by simp))
  have hS : (none : Option V) ∈ (some '' U)ᶜ := by simp
  obtain ⟨P', hF', hpack, hlen, hEq, hleave⟩ :=
    decode hP hdec.toIsPacking hX hcov hE hS hl
  have hset : some ⁻¹' (some '' U)ᶜ = Uᶜ := by
    ext x
    simp
  rw [hset] at hEq
  have hU1 : ∀ x ∈ pull D₁, x ∈ U := by
    intro x hx
    have : some x ∈ D₁ := by rw [← map_pull hn1]; exact some_mem_list.2 hx
    exact (Option.some_injective V).mem_set_image.1 (hD1 _ this)
  have hU2 : ∀ x ∈ pull D₂, x ∈ U := by
    intro x hx
    have : some x ∈ D₂ := by rw [← map_pull hn2]; exact some_mem_list.2 hx
    exact (Option.some_injective V).mem_set_image.1 (hD2 _ this)
  have hl1 : (pull D₁).length = m₁ := by
    have := congrArg List.length (map_pull hn1)
    rw [List.length_map] at this
    rw [this, h1]
  have hl2 : (pull D₂).length = m₂ := by
    have := congrArg List.length (map_pull hn2)
    rw [List.length_map] at this
    rw [this, h2]
  refine ⟨newF Q, P', pull D₁, pull D₂, ⟨⟨hF', hpack⟩, ?_⟩, hlen, hl1, hl2, hU1, hU2, hEq⟩
  refine Finset.eq_empty_iff_forall_notMem.2 fun e he => ?_
  have := (hleave e).1 he
  rw [(isDecomp_iff_leave_eq_empty.1 hdec).2] at this
  simp at this


end Enc

end EvEnc

end Alspach
