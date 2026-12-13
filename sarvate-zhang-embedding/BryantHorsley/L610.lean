module

public import BryantHorsley.AHM
public import BryantHorsley.DoyenWilson

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/-!
# Bryant–Horsley Lemma 6.10 (cited there from Bryant, JCTA 106 (2004))

**Statement (BH Lemma 6.10).** Let `w ≤ u`, let `U, W` be disjoint with `|U| = u`, `|W| = w`, and
let `(U ∪ W, B)` be a PSTS with leave `G` such that `G` is bipartite with bipartition `{U, W}`,
`deg_G(y) = u + 1 - w` for every `y ∈ W` and `deg_G(x) ≤ u + 1 - w` for every `x ∈ U`. Then
`(U ∪ W, B)` embeds in an STS of order `2u + 1`.

Lean: `BryantHorsley.L610.lemma_6_10`. Points are a Fintype `V` covered by the disjoint Finsets
`U`, `W`; bipartite means every leave edge has one end in `U` and one in `W`; the conclusion is a
complete PSTS on `Fin (2 * |U| + 1)` with an embedding of `B` (the form Lemma 6.11 consumes:
compose with the U-good embedding of `(U, A)`, then the order is `2u + 1`).
The engine is `L610.core` (induction on `k = 2u + 1 - |V|`, one new point per step).

## Paper proof

Write `n = u + w = |U ∪ W|` and `t = u + 1 - w`, so `n + t = 2u + 1`. Induct on `t`, keeping
`U` fixed and letting `W` grow by one point per step (W is always the complement of `U`).

*Parity.* In a PSTS on `n` points the leave degree of `x` is `n - 1 - 2 r(x)`, so every leave
degree is `≡ n - 1 (mod 2)`.

*Base `t = 0`.* Every leave degree is `0`, so the leave is empty: `B` is already an STS of order
`n = 2u + 1`.

*Step `t ≥ 1`.* (1) *Matching.* Every `y ∈ W` has exactly `t` leave neighbours, all in `U`;
every `x ∈ U` has at most `t`. Hall's theorem with `|U| + |W| - |W|` dummy rows joined to the
non-tight points (AHM Lemma 2's device, `AHM.exists_sdr_tight`) gives an injective
`g : W → U` with `y g(y)` a leave edge for every `y ∈ W` and whose image contains every
`x ∈ U` of leave degree exactly `t`. (Equivalently: one colour class of a König `t`-edge-colouring.)
(2) *New point.* Add a point `α` and the triples `{α, y, g(y)}` for `y ∈ W`. These are pairwise
edge-disjoint (a common pair would contain a point `z ≠ α`; if `z ∈ W` it is the owner `y` of the
triple, if `z ∈ U` it is `g(y)`, and `g` is injective) and avoid the pairs of `B` (their old pair
`y g(y)` is a leave edge). Call the result `B'` on `n + 1` points, with `W' = W ∪ {α}`.
(3) *New leave `G'`.* `G' = G - {y g(y)} + {α x : x ∈ U \ g(W)}`. It is bipartite across
`{U, W'}`. Degrees: `α` has `u - w = (u + 1) - (w + 1)`; `y ∈ W` loses its edge to `g(y)`:
`t - 1`; `x ∈ g(W)` loses one edge: `≤ t - 1`; `x ∈ U \ g(W)` gains the edge to `α`, but such
`x` has degree `≠ t` by the choice of `g`, hence `≤ t - 2` by parity (`deg x ≡ n - 1 ≡ t (mod 2)`
since `n + t` is odd), so `≤ t - 1` after. So `B'` on `U ∪ W'` satisfies the hypotheses with
`t - 1`, and `n + 1 + (t - 1) = 2u + 1`.
(4) By induction `B'` embeds in an STS of order `2u + 1`, and `B` embeds in `B'`. ∎

`w ≤ u` is used only to make `n + t = 2u + 1` (for `w = u + 1` the input is already an STS).
-/

namespace BryantHorsley
namespace L610

open Finset BryantHorsley.Graph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The new points are `none`; old points are `some x`. -/
def someE : V ↪ Option V := ⟨some, Option.some_injective V⟩

@[simp] theorem someE_apply (a : V) : someE a = some a := rfl

@[simp] theorem some_mem_map {a : V} {S : Finset V} : some a ∈ S.map someE ↔ a ∈ S := by
  simp [Finset.mem_map]

@[simp] theorem none_not_mem_map {S : Finset V} : (none : Option V) ∉ S.map someE := by
  simp [Finset.mem_map]

/-! ## The matching (Hall with dummies) -/

theorem exists_matching (B : PSTS V) (U : Finset V) (k : ℕ)
    (hbip : ∀ x y, B.leave.Adj x y → (x ∈ U ↔ y ∉ U))
    (hW : ∀ y, y ∉ U → Graph.degree B.leave y = k + 1)
    (hU : ∀ x ∈ U, Graph.degree B.leave x ≤ k + 1) :
    ∃ g : V → V, (∀ y, y ∉ U → B.leave.Adj y (g y)) ∧
      (∀ y₁ y₂, y₁ ∉ U → y₂ ∉ U → g y₁ = g y₂ → y₁ = y₂) ∧
      ∀ x ∈ U, Graph.degree B.leave x = k + 1 → ∃ y, y ∉ U ∧ g y = x := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨id, fun y => isEmptyElim y, fun y => isEmptyElim y, fun x => isEmptyElim x⟩
  have hsub : ∀ x, Uᶜ.filter (fun i => x ∈ neighborsWithin B.leave univ i) ⊆
      neighborsWithin B.leave univ x := by
    intro x i hi
    rw [mem_filter, mem_neighborsWithin] at hi
    exact mem_neighborsWithin.mpr ⟨mem_univ _, hi.2.2.symm⟩
  obtain ⟨g, hgA, hginj, hgT⟩ := AHM.exists_sdr_tight (ι := V) (α := V) Uᶜ
    (fun i => neighborsWithin B.leave univ i) (k + 1) (Nat.succ_pos k)
    (fun i hi => hW i (mem_compl.mp hi))
    (fun x => by
      refine (card_le_card (hsub x)).trans ?_
      by_cases hx : x ∈ U
      · exact hU x hx
      · exact (hW x hx).le)
    (card_le_univ _)
  refine ⟨g, fun y hy => (mem_neighborsWithin.mp (hgA y (mem_compl.mpr hy))).2,
    fun y₁ y₂ h₁ h₂ e => hginj y₁ (mem_compl.mpr h₁) y₂ (mem_compl.mpr h₂) e, ?_⟩
  intro x hx hdeg
  have heq : Uᶜ.filter (fun i => x ∈ neighborsWithin B.leave univ i) =
      neighborsWithin B.leave univ x := by
    apply (hsub x).antisymm
    intro i hi
    have hadj := (mem_neighborsWithin.mp hi).2
    rw [mem_filter, mem_compl, mem_neighborsWithin]
    exact ⟨(hbip x i hadj).mp hx, mem_univ _, hadj.symm⟩
  obtain ⟨i, hi, e⟩ := hgT x (by rw [heq]; exact hdeg)
  exact ⟨i, mem_compl.mp hi, e⟩

/-! ## One new point: the star blocks `{none, y, g y}` -/

/-- A matching from the complement of `U` into `U` along leave edges. -/
structure Matching (B : PSTS V) (U : Finset V) (g : V → V) : Prop where
  adj : ∀ y, y ∉ U → B.leave.Adj y (g y)
  mem : ∀ y, y ∉ U → g y ∈ U
  inj : ∀ y₁ y₂, y₁ ∉ U → y₂ ∉ U → g y₁ = g y₂ → y₁ = y₂

def starBlock (g : V → V) (y : V) : Finset (Option V) := {none, some y, some (g y)}

theorem mem_starBlock {g : V → V} {y : V} {p : Option V} :
    p ∈ starBlock g y ↔ p = none ∨ p = some y ∨ p = some (g y) := by
  simp [starBlock]

variable {B : PSTS V} {U : Finset V} {g : V → V}

theorem star_owner (h : Matching B U g) {y y' z : V} (hy : y ∉ U) (hy' : y' ∉ U)
    (hz : some z ∈ starBlock g y) (hz' : some z ∈ starBlock g y') : y = y' := by
  simp only [mem_starBlock, reduceCtorEq, false_or, Option.some.injEq] at hz hz'
  rcases hz with hz | hz <;> rcases hz' with hz' | hz'
  · exact hz.symm.trans hz'
  · exact absurd (by rw [← hz, hz']; exact h.mem y' hy') hy
  · exact absurd (by rw [← hz', hz]; exact h.mem y hy) hy'
  · exact h.inj y y' hy hy' (hz.symm.trans hz')

noncomputable def starPSTS (h : Matching B U g) : PSTS (Option V) where
  blocks := Uᶜ.image (starBlock g)
  triple := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    have hne : y ≠ g y := fun e => mem_compl.mp hy (by rw [e]; exact h.mem y (mem_compl.mp hy))
    rw [starBlock, card_insert_of_notMem (by simp), card_pair (by simpa using hne)]
  pair_unique := by
    intro s t p q hs ht hpq hps hqs hpt hqt
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    obtain ⟨y', hy', rfl⟩ := mem_image.mp ht
    have key : ∀ z, some z ∈ starBlock g y → some z ∈ starBlock g y' →
        starBlock g y = starBlock g y' := fun z hz hz' => by
      rw [star_owner h (mem_compl.mp hy) (mem_compl.mp hy') hz hz']
    cases p with
    | some z => exact key z hps hpt
    | none =>
      cases q with
      | none => exact absurd rfl hpq
      | some z => exact key z hqs hqt

theorem star_covered_iff (h : Matching B U g) {p q : Option V} :
    (starPSTS h).Covered p q ↔ ∃ y, y ∉ U ∧ p ∈ starBlock g y ∧ q ∈ starBlock g y := by
  constructor
  · rintro ⟨t, ht, hp, hq⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    exact ⟨y, mem_compl.mp hy, hp, hq⟩
  · rintro ⟨y, hy, hp, hq⟩
    exact ⟨_, mem_image.mpr ⟨y, mem_compl.mpr hy, rfl⟩, hp, hq⟩

theorem star_covered_some (h : Matching B U g) {a b : V} (hab : a ≠ b) :
    (starPSTS h).Covered (some a) (some b) ↔ (a ∉ U ∧ b = g a) ∨ (b ∉ U ∧ a = g b) := by
  rw [star_covered_iff]
  simp only [mem_starBlock, reduceCtorEq, false_or, Option.some.injEq]
  constructor
  · rintro ⟨y, hy, ha | ha, hb | hb⟩
    · exact absurd (ha.trans hb.symm) hab
    · left; subst ha; exact ⟨hy, hb⟩
    · right; subst hb; exact ⟨hy, ha⟩
    · exact absurd (ha.trans hb.symm) hab
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨a, ha, Or.inl rfl, Or.inr hb⟩
    · exact ⟨b, hb, Or.inr ha, Or.inl rfl⟩

theorem plus_disjoint (h : Matching B U g) : ∀ p q, p ≠ q →
    (AHM.mapPSTS B someE).Covered p q → (starPSTS h).Covered p q → False := by
  intro p q hpq h1 h2
  obtain ⟨a, b, rfl, rfl, hab⟩ := AHM.covered_map_range h1
  have hne : a ≠ b := fun e => hpq (by rw [e])
  rcases (star_covered_some h hne).mp h2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact (h.adj a ha).2 (by rw [← hb]; exact hab)
  · exact (h.adj b hb).2 (by rw [← ha]; exact (B.covered_comm a b).mp hab)

/-- `B` plus one new point `none` and the star blocks. -/
noncomputable def plusPSTS (h : Matching B U g) : PSTS (Option V) :=
  AHM.unionPSTS (AHM.mapPSTS B someE) (starPSTS h) (plus_disjoint h)

theorem plus_covered (h : Matching B U g) {p q : Option V} :
    (plusPSTS h).Covered p q ↔ (AHM.mapPSTS B someE).Covered p q ∨ (starPSTS h).Covered p q :=
  AHM.covered_unionPSTS

theorem plus_mem_of_mem (h : Matching B U g) {t : Finset V} (ht : t ∈ B.blocks) :
    t.map someE ∈ (plusPSTS h).blocks :=
  mem_union_left _ (AHM.mem_mapPSTS.mpr ⟨t, ht, rfl⟩)

theorem map_not_covered_none {p : Option V} : ¬ (AHM.mapPSTS B someE).Covered none p := by
  intro hc
  obtain ⟨a, b, ha, -, -⟩ := AHM.covered_map_range hc
  simp at ha

theorem plus_leave_none (h : Matching B U g) {z : V} :
    (plusPSTS h).leave.Adj none (some z) ↔ z ∈ U ∧ ∀ y, y ∉ U → g y ≠ z := by
  rw [PSTS.leave_adj, plus_covered, star_covered_iff]
  constructor
  · rintro ⟨-, hc⟩
    refine ⟨?_, fun y hy e => hc (Or.inr ⟨y, hy, by simp [mem_starBlock],
      by simp [mem_starBlock, e]⟩)⟩
    by_contra hz
    exact hc (Or.inr ⟨z, hz, by simp [mem_starBlock], by simp [mem_starBlock]⟩)
  · rintro ⟨hz, hn⟩
    refine ⟨by simp, ?_⟩
    rintro (hc | ⟨y, hy, -, hc⟩)
    · exact map_not_covered_none hc
    · simp only [mem_starBlock, reduceCtorEq, false_or, Option.some.injEq] at hc
      rcases hc with hc | hc
      · exact hy (hc ▸ hz)
      · exact hn y hy hc.symm

theorem plus_leave_some (h : Matching B U g) {a b : V} :
    (plusPSTS h).leave.Adj (some a) (some b) ↔
      B.leave.Adj a b ∧ ¬ (a ∉ U ∧ b = g a) ∧ ¬ (b ∉ U ∧ a = g b) := by
  have hm : (AHM.mapPSTS B someE).Covered (some a) (some b) ↔ B.Covered a b :=
    AHM.covered_mapPSTS_iff (f := someE) (x := a) (y := b)
  rw [PSTS.leave_adj, PSTS.leave_adj, plus_covered]
  constructor
  · rintro ⟨hne, hc⟩
    have hab : a ≠ b := fun e => hne (by rw [e])
    exact ⟨⟨hab, fun h' => hc (Or.inl (hm.mpr h'))⟩,
      fun h' => hc (Or.inr ((star_covered_some h hab).mpr (Or.inl h'))),
      fun h' => hc (Or.inr ((star_covered_some h hab).mpr (Or.inr h')))⟩
  · rintro ⟨⟨hab, hc⟩, h1, h2⟩
    refine ⟨fun e => hab (Option.some.inj e), ?_⟩
    rintro (h' | h')
    · exact hc (hm.mp h')
    · rcases (star_covered_some h hab).mp h' with h' | h'
      · exact h1 h'
      · exact h2 h'

theorem plus_bip (h : Matching B U g) (hbip : ∀ x y, B.leave.Adj x y → (x ∈ U ↔ y ∉ U)) :
    ∀ p q, (plusPSTS h).leave.Adj p q → (p ∈ U.map someE ↔ q ∉ U.map someE) := by
  intro p q hpq
  cases p with
  | none =>
    cases q with
    | none => exact (hpq.ne rfl).elim
    | some z => simp [(plus_leave_none h).mp hpq |>.1]
  | some a =>
    cases q with
    | none => simp [(plus_leave_none h).mp hpq.symm |>.1]
    | some b => simpa using hbip a b ((plus_leave_some h).mp hpq).1

/-! ## Degrees in the new leave -/

theorem plus_degree_none (h : Matching B U g) :
    Graph.degree (plusPSTS h).leave none + (Uᶜ).card = U.card := by
  have he : neighborsWithin (plusPSTS h).leave univ none = (U \ Uᶜ.image g).map someE := by
    ext p
    cases p with
    | none => simp
    | some z =>
      rw [mem_neighborsWithin, plus_leave_none, some_mem_map, mem_sdiff, mem_image]
      simp only [mem_univ, true_and, mem_compl]
      constructor
      · rintro ⟨hz, hn⟩
        exact ⟨hz, fun ⟨y, hy, e⟩ => hn y hy e⟩
      · rintro ⟨hz, hn⟩
        exact ⟨hz, fun y hy e => hn ⟨y, hy, e⟩⟩
  have hsub : Uᶜ.image g ⊆ U := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact h.mem y (mem_compl.mp hy)
  have hci : (Uᶜ.image g).card = (Uᶜ).card := card_image_of_injOn (fun y₁ h₁ y₂ h₂ e =>
    h.inj y₁ y₂ (mem_compl.mp (mem_coe.mp h₁)) (mem_compl.mp (mem_coe.mp h₂)) e)
  unfold Graph.degree
  rw [he, card_map, ← hci]
  exact card_sdiff_add_card_eq_card hsub

theorem plus_degree_out (h : Matching B U g) (hbip : ∀ x y, B.leave.Adj x y → (x ∈ U ↔ y ∉ U))
    {y : V} (hy : y ∉ U) :
    Graph.degree (plusPSTS h).leave (some y) + 1 = Graph.degree B.leave y := by
  have he : neighborsWithin (plusPSTS h).leave univ (some y) =
      ((neighborsWithin B.leave univ y).erase (g y)).map someE := by
    ext p
    cases p with
    | none =>
      simp only [mem_neighborsWithin, mem_univ, true_and, none_not_mem_map, iff_false]
      intro hp
      exact hy ((plus_leave_none h).mp hp.symm).1
    | some b =>
      rw [mem_neighborsWithin, plus_leave_some, some_mem_map, mem_erase, mem_neighborsWithin]
      simp only [mem_univ, true_and]
      constructor
      · rintro ⟨hb, h1, -⟩
        exact ⟨fun e => h1 ⟨hy, e⟩, hb⟩
      · rintro ⟨hne, hb⟩
        exact ⟨hb, fun h' => hne h'.2, fun h' => hy ((hbip y b hb).mpr h'.1)⟩
  unfold Graph.degree
  rw [he, card_map, card_erase_add_one (mem_neighborsWithin.mpr ⟨mem_univ _, h.adj y hy⟩)]

theorem plus_degree_matched (h : Matching B U g) {x y₀ : V} (hx : x ∈ U) (hy₀ : y₀ ∉ U)
    (e : g y₀ = x) : Graph.degree (plusPSTS h).leave (some x) + 1 = Graph.degree B.leave x := by
  have he : neighborsWithin (plusPSTS h).leave univ (some x) =
      ((neighborsWithin B.leave univ x).erase y₀).map someE := by
    ext p
    cases p with
    | none =>
      simp only [mem_neighborsWithin, mem_univ, true_and, none_not_mem_map, iff_false]
      intro hp
      exact ((plus_leave_none h).mp hp.symm).2 y₀ hy₀ e
    | some b =>
      rw [mem_neighborsWithin, plus_leave_some, some_mem_map, mem_erase, mem_neighborsWithin]
      simp only [mem_univ, true_and]
      constructor
      · rintro ⟨hb, -, h2⟩
        refine ⟨fun hby => h2 ⟨hby ▸ hy₀, ?_⟩, hb⟩
        rw [hby, e]
      · rintro ⟨hne, hb⟩
        exact ⟨hb, fun h' => h'.1 hx,
          fun h' => hne (h.inj b y₀ h'.1 hy₀ (h'.2.symm.trans e.symm))⟩
  have hmem : y₀ ∈ neighborsWithin B.leave univ x :=
    mem_neighborsWithin.mpr ⟨mem_univ _, e ▸ (h.adj y₀ hy₀).symm⟩
  unfold Graph.degree
  rw [he, card_map, card_erase_add_one hmem]

theorem plus_degree_free (h : Matching B U g) {x : V} (hx : x ∈ U)
    (hn : ∀ y, y ∉ U → g y ≠ x) :
    Graph.degree (plusPSTS h).leave (some x) = Graph.degree B.leave x + 1 := by
  have he : neighborsWithin (plusPSTS h).leave univ (some x) =
      insert none ((neighborsWithin B.leave univ x).map someE) := by
    ext p
    cases p with
    | none =>
      simp only [mem_neighborsWithin, mem_univ, true_and, mem_insert_self, iff_true]
      exact ((plus_leave_none h).mpr ⟨hx, hn⟩).symm
    | some b =>
      rw [mem_neighborsWithin, plus_leave_some, mem_insert, some_mem_map, mem_neighborsWithin]
      simp only [mem_univ, true_and, reduceCtorEq, false_or]
      constructor
      · exact fun h' => h'.1
      · exact fun hb => ⟨hb, fun h' => h'.1 hx, fun h' => hn b h'.1 h'.2.symm⟩
  unfold Graph.degree
  rw [he, card_insert_of_notMem none_not_mem_map, card_map]

/-! ## The induction -/

/-- Induction on `k = 2u + 1 - |V|`: a PSTS on `V` whose leave is bipartite across `U` and its
complement, with degree `k` off `U` and at most `k` on `U`, embeds in an STS on `|V| + k` points. -/
theorem core (k : ℕ) : ∀ {V : Type u} [Fintype V] [DecidableEq V] (B : PSTS V) (U : Finset V),
    Fintype.card V + k = 2 * U.card + 1 →
    (∀ x y, B.leave.Adj x y → (x ∈ U ↔ y ∉ U)) →
    (∀ y, y ∉ U → Graph.degree B.leave y = k) →
    (∀ x ∈ U, Graph.degree B.leave x ≤ k) →
    ∃ (X : Type u) (_ : Fintype X) (C : PSTS X), C.Complete ∧
      Fintype.card X = Fintype.card V + k ∧ Nonempty (B.Embedding C) := by
  induction k with
  | zero =>
    intro V _ _ B U _ _ hW hU
    refine ⟨V, inferInstance, B, ?_, rfl,
      ⟨⟨Function.Embedding.refl V, fun t ht => by simpa using ht⟩⟩⟩
    intro x y hxy
    by_contra hc
    have hpos : 0 < Graph.degree B.leave x := by
      unfold Graph.degree
      exact card_pos.mpr ⟨y, mem_neighborsWithin.mpr ⟨mem_univ _, ⟨hxy, hc⟩⟩⟩
    by_cases hx : x ∈ U
    · have := hU x hx
      omega
    · have := hW x hx
      omega
  | succ k ih =>
    intro V _ _ B U hcard hbip hW hU
    obtain ⟨g, hadj, hinj, hcov⟩ := exists_matching B U k hbip hW hU
    have hg : ∀ y, y ∉ U → g y ∈ U := fun y hy =>
      not_not.mp (fun h' => hy ((hbip y (g y) (hadj y hy)).mpr h'))
    let hM : Matching B U g := ⟨hadj, hg, hinj⟩
    have hUc : (Uᶜ).card = Fintype.card V - U.card := card_compl U
    have hUle : U.card ≤ Fintype.card V := card_le_univ U
    obtain ⟨X, hX, C, hC, hXc, ⟨e⟩⟩ := ih (plusPSTS hM) (U.map someE)
      (by rw [Fintype.card_option, card_map]; omega)
      (plus_bip hM hbip)
      (by
        intro p hp
        cases p with
        | none =>
          have := plus_degree_none hM
          omega
        | some y =>
          have hy : y ∉ U := by simpa using hp
          have h1 := plus_degree_out hM hbip hy
          have h2 := hW y hy
          omega)
      (by
        intro p hp
        cases p with
        | none => simp at hp
        | some x =>
          have hx : x ∈ U := by simpa using hp
          have h2 := hU x hx
          by_cases hm : ∃ y, y ∉ U ∧ g y = x
          · obtain ⟨y₀, hy₀, e⟩ := hm
            have h1 := plus_degree_matched hM hx hy₀ e
            omega
          · push_neg at hm
            have h1 := plus_degree_free hM hx hm
            have h3 : Graph.degree B.leave x ≠ k + 1 := fun hd => by
              obtain ⟨y, hy, e⟩ := hcov x hx hd
              exact hm y hy e
            have h4 := B.leave_degree_parity x
            have h5 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
            omega)
    refine ⟨X, hX, C, hC, by rw [hXc, Fintype.card_option]; omega,
      ⟨⟨someE.trans e.points, fun t ht => ?_⟩⟩⟩
    have hb := e.block_mem (plus_mem_of_mem hM ht)
    rwa [Finset.map_map] at hb

/-! ## BH Lemma 6.10 -/

/-- **BH Lemma 6.10** (Bryant 2004). `|U| = u`, `|W| = w ≤ u`, `U ∪ W` all points, leave bipartite
across `{U, W}`, degree `u + 1 - w` on `W` and at most that on `U`: the PSTS embeds in an STS of
order `2u + 1`. -/
theorem lemma_6_10 (B : PSTS V) (U W : Finset V)
    (hUW : Disjoint U W) (hcover : ∀ x, x ∈ U ∨ x ∈ W) (hwu : W.card ≤ U.card)
    (hbip : ∀ x y, B.leave.Adj x y → (x ∈ U ∧ y ∈ W) ∨ (x ∈ W ∧ y ∈ U))
    (hW : ∀ y ∈ W, Graph.degree B.leave y = U.card + 1 - W.card)
    (hU : ∀ x ∈ U, Graph.degree B.leave x ≤ U.card + 1 - W.card) :
    ∃ C : PSTS (Fin (2 * U.card + 1)), C.Complete ∧ Nonempty (B.Embedding C) := by
  have hnotU : ∀ y, y ∉ U ↔ y ∈ W := fun y =>
    ⟨fun h => (hcover y).resolve_left h, fun h hu => disjoint_left.mp hUW hu h⟩
  have hcard : Fintype.card V = U.card + W.card := by
    have h1 := card_union_of_disjoint hUW
    have hu : U ∪ W = univ := eq_univ_of_forall fun x => mem_union.mpr (hcover x)
    rw [hu, card_univ] at h1
    exact h1
  have bip : ∀ x y, B.leave.Adj x y → (x ∈ U ↔ y ∉ U) := by
    intro x y h
    rcases hbip x y h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨fun _ => (hnotU y).mpr hy, fun _ => hx⟩
    · exact ⟨fun h' => absurd h' ((hnotU x).mpr hx), fun h' => absurd hy h'⟩
  obtain ⟨X, hX, C, hC, hXc, ⟨e⟩⟩ := core (U.card + 1 - W.card) B U (by omega) bip
    (fun y hy => hW y ((hnotU y).mp hy)) hU
  exact PSTS.embedsAtOrder hC e (by rw [hXc, hcard]; omega)

end L610
end BryantHorsley
