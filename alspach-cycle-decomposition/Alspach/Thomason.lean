module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.List.Cycle
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Intervals
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

@[expose] public section

/-!
# Thomason's theorem on Hamilton pairs (Thomason 1978, Theorem 2.1)

Source: A. G. Thomason, *Hamiltonian cycles and uniquely edge colourable graphs*,
Ann. Discrete Math. 3 (1978), Section 2.

Long (Bryant–Horsley 2009) Theorem 3.1 is the consequence used in Long Lemma 3.4:
a 4-regular multigraph with a Hamilton decomposition has a second one.

## Encoding

A multigraph is a vertex set `Vs : Finset V`, an edge set `Es : Finset E` and two endpoint maps
`s t : E → V` (orientation is irrelevant; a loop has `s e = t e`). Parallel edges are distinct
elements of `E`. The degree of `v` in an edge set `H` counts endpoints (a loop counts twice).
`IsHam Vs s t H`: every vertex of `Vs` has degree 2 in `H` and `H` connects all of `Vs`;
with at least 3 vertices this is exactly a Hamilton cycle (with 2 vertices, a 2-cycle).
`HP Vs Es s t`: the edge sets `H ⊆ Es` with `H` and `Es \ H` both Hamilton, i.e. ordered
Hamilton pairs; `Pc x y` counts those with `x, y ∈ H`, which is the number of (unordered)
Hamilton pairs in which `x` and `y` lie in the same cycle (`H` is the cycle through `x`).

## Main results
* `thomason`: `3 ≤ |Vs|`, 4-regular ⇒ `Pc x y` is even for all edges `x y` (Theorem 2.1).
* `second_decomposition`: with `3 ≤ |Vs|`, every Hamilton pair `{H₀, Es \ H₀}` has a different one.
* `second_decomposition_two`: the same on 2 vertices (4 parallel edges, 3 decompositions).

Proof as Thomason's: split off a vertex `u` (replace edges `u u₁, u u₂` by `u₁ u₂` and
`u ū₁, u ū₂` by `ū₁ ū₂`), giving `|P(z₁,z₂)| = |Q'(z,z̄)|`, induction on `|Vs|`
(the 2-vertex graph is the base, through `Q`), then the symmetric-difference identity
`Q(x,y) = P(x,z) Δ P(z,y)` along a path of edges.
-/

namespace Alspach.Thomason

open Finset
open scoped Classical

noncomputable section

variable {V E : Type*}

/-- Number of endpoints of `e` equal to `v` (a loop at `v` counts 2). -/
def inc (s t : E → V) (v : V) (e : E) : ℕ :=
  (if s e = v then 1 else 0) + (if t e = v then 1 else 0)

/-- Degree of `v` in the edge set `H`. -/
def deg (s t : E → V) (H : Finset E) (v : V) : ℕ := ∑ e ∈ H, inc s t v e

/-- `x` and `y` are joined by an edge of `H`. -/
def Adj (s t : E → V) (H : Finset E) (x y : V) : Prop :=
  ∃ e ∈ H, (s e = x ∧ t e = y) ∨ (s e = y ∧ t e = x)

/-- `H` is a Hamilton cycle on `Vs`: 2-regular on `Vs` and connected on `Vs`. -/
def IsHam (Vs : Finset V) (s t : E → V) (H : Finset E) : Prop :=
  (∀ v ∈ Vs, deg s t H v = 2) ∧ ∀ x ∈ Vs, ∀ y ∈ Vs, Relation.ReflTransGen (Adj s t H) x y

/-- Ordered Hamilton pairs: `H ⊆ Es` with `H` and `Es \ H` Hamilton. -/
def HP (Vs : Finset V) (Es : Finset E) (s t : E → V) : Finset (Finset E) :=
  Es.powerset.filter (fun H => IsHam Vs s t H ∧ IsHam Vs s t (Es \ H))

/-- `|P(x,y)|`: Hamilton pairs with `x` and `y` in the same cycle. -/
def Pc (Vs : Finset V) (Es : Finset E) (s t : E → V) (x y : E) : ℕ :=
  ((HP Vs Es s t).filter (fun H => x ∈ H ∧ y ∈ H)).card

/-- `|Q(x,y)|`: Hamilton pairs with `x` and `y` in different cycles. -/
def Qc (Vs : Finset V) (Es : Finset E) (s t : E → V) (x y : E) : ℕ :=
  ((HP Vs Es s t).filter (fun H => x ∈ H ∧ y ∉ H)).card

/-- The end of `e` other than `u`. -/
def other (s t : E → V) (u : V) (e : E) : V := if s e = u then t e else s e

/-- Edges of `Es` at `u`. -/
def star (s t : E → V) (Es : Finset E) (u : V) : Finset E :=
  Es.filter (fun e => s e = u ∨ t e = u)

/-- Endpoints of edges lie in `Vs`. -/
def WF (Vs : Finset V) (Es : Finset E) (s t : E → V) : Prop := ∀ e ∈ Es, s e ∈ Vs ∧ t e ∈ Vs

/-- 4-regular. -/
def Reg4 (Vs : Finset V) (Es : Finset E) (s t : E → V) : Prop := ∀ v ∈ Vs, deg s t Es v = 4

/-- Move `u` to `p`, fix everything else. -/
def proj (u p w : V) : V := if w = u then p else w

/-! ### Small lemmas -/

theorem mem_star {s t : E → V} {Es : Finset E} {u : V} {e : E} :
    e ∈ star s t Es u ↔ e ∈ Es ∧ (s e = u ∨ t e = u) := mem_filter

theorem mem_HP {Vs : Finset V} {Es : Finset E} {s t : E → V} {H : Finset E} :
    H ∈ HP Vs Es s t ↔ H ⊆ Es ∧ IsHam Vs s t H ∧ IsHam Vs s t (Es \ H) := by
  simp only [HP, mem_filter, mem_powerset]

theorem compl_mem_HP {Vs : Finset V} {Es : Finset E} {s t : E → V} {H : Finset E}
    (h : H ∈ HP Vs Es s t) : Es \ H ∈ HP Vs Es s t := by
  obtain ⟨h1, h2, h3⟩ := mem_HP.1 h
  refine mem_HP.2 ⟨sdiff_subset, h3, ?_⟩
  rwa [Finset.sdiff_sdiff_eq_self h1]

theorem exists_ne_mem {α : Type*} {S : Finset α} (h : 1 < S.card) (a : α) : ∃ b ∈ S, b ≠ a := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h
  by_cases hxa : x = a
  · exact ⟨y, hy, fun h => hxy (hxa.trans h.symm)⟩
  · exact ⟨x, hx, hxa⟩

theorem adj_symm {s t : E → V} {H : Finset E} {x y : V} (h : Adj s t H x y) : Adj s t H y x := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

theorem adj_mem {s t : E → V} {H : Finset E} {e : E} (he : e ∈ H) : Adj s t H (s e) (t e) :=
  ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

theorem rtg_symm {s t : E → V} {H : Finset E} {x y : V}
    (h : Relation.ReflTransGen (Adj s t H) x y) : Relation.ReflTransGen (Adj s t H) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm hbc) ih

theorem rtg_lift {α β : Type*} {r : α → α → Prop} {p : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → Relation.ReflTransGen p (f a) (f b)) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p (f a) (f b) := by
  induction hab with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.trans (h _ _ hbc)

theorem rtg_pair {α : Type*} {r : α → α → Prop} {p q a b : α}
    (hpq : Relation.ReflTransGen r p q) (hqp : Relation.ReflTransGen r q p)
    (ha : a = p ∨ a = q) (hb : b = p ∨ b = q) : Relation.ReflTransGen r a b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact .refl
  · exact hpq
  · exact hqp
  · exact .refl

theorem proj_ne {u p w : V} (h : w ≠ u) : proj u p w = w := by simp [proj, h]

theorem proj_self {u p : V} : proj u p u = p := by simp [proj]

theorem proj_of_mem {u p w : V} (hp : p ≠ u) (h : w = u ∨ w = p) : proj u p w = p := by
  rcases h with rfl | rfl
  · exact proj_self
  · exact proj_ne hp

theorem proj_of_mem2 {u p q w : V} (hq : q ≠ u) (h : w = u ∨ w = q) :
    proj u p w = p ∨ proj u p w = q := by
  rcases h with rfl | rfl
  · exact Or.inl proj_self
  · exact Or.inr (proj_ne hq)

theorem ends_mem {s t : E → V} {e : E} {x y x' y' : V}
    (h : (s e = x ∧ t e = y) ∨ (s e = y ∧ t e = x))
    (h' : (s e = x' ∧ t e = y') ∨ (s e = y' ∧ t e = x')) :
    (x = x' ∨ x = y') ∧ (y = x' ∨ y = y') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [h3, h4]

theorem ends_of_inc_one {s t : E → V} {u : V} {e : E} (h : inc s t u e = 1) :
    (s e = u ∧ t e = other s t u e) ∨ (s e = other s t u e ∧ t e = u) := by
  unfold inc at h; unfold other
  by_cases hs : s e = u
  · left; exact ⟨hs, by simp [hs]⟩
  · right
    have ht : t e = u := by
      by_contra ht; simp [hs, ht] at h
    exact ⟨by simp [hs], ht⟩

theorem other_ne {s t : E → V} {u : V} {e : E} (h : inc s t u e = 1) : other s t u e ≠ u := by
  unfold inc at h; unfold other
  by_cases hs : s e = u
  · rw [if_pos hs]; intro ht; simp [hs, ht] at h
  · rw [if_neg hs]; exact hs

theorem inc_of_ne {s t : E → V} {u v : V} {e : E} (h : inc s t u e = 1) (hv : v ≠ u) :
    inc s t v e = if other s t u e = v then 1 else 0 := by
  have huv : u ≠ v := Ne.symm hv
  rcases ends_of_inc_one h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [inc, h1, h2, if_neg huv, zero_add]
  · simp only [inc, h1, h2, if_neg huv, add_zero]

theorem inc_one {s t : E → V} {u : V} {e : E} (hst : s e ≠ t e) (h : s e = u ∨ t e = u) :
    inc s t u e = 1 := by
  unfold inc
  rcases h with h | h
  · have : t e ≠ u := fun h' => hst (h.trans h'.symm)
    simp [h, this]
  · have : s e ≠ u := fun h' => hst (h'.trans h.symm)
    simp [h, this]

theorem inc_zero {s t : E → V} {u : V} {e : E} (h : ¬(s e = u ∨ t e = u)) : inc s t u e = 0 := by
  push_neg at h
  simp [inc, h.1, h.2]

theorem inc_congr {s t s' t' : E → V} {v : V} {e : E} (hs : s' e = s e) (ht : t' e = t e) :
    inc s' t' v e = inc s t v e := by
  simp only [inc, hs, ht]

theorem other_congr {s t s' t' : E → V} {u : V} {e : E} (hs : s' e = s e) (ht : t' e = t e) :
    other s' t' u e = other s t u e := by
  simp only [other, hs, ht]

theorem deg_eq_card {s t : E → V} {H : Finset E} {v : V} (h : ∀ e ∈ H, s e ≠ t e) :
    deg s t H v = (H.filter (fun e => s e = v ∨ t e = v)).card := by
  rw [card_filter]; unfold deg
  apply sum_congr rfl; intro e he
  have hne := h e he
  unfold inc
  by_cases hs : s e = v <;> by_cases ht : t e = v
  · exact absurd (hs.trans ht.symm) hne
  · simp [hs, ht]
  · simp [hs, ht]
  · simp [hs, ht]

theorem deg_split {s t s' t' : E → V} {H : Finset E} {a b : E} {u v : V}
    (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b)
    (hau : inc s t u a = 1) (hbu : inc s t u b = 1)
    (hs' : ∀ e ∈ H, e ≠ a → s' e = s e) (ht' : ∀ e ∈ H, e ≠ a → t' e = t e)
    (hsa : s' a = other s t u a) (hta : t' a = other s t u b) (hv : v ≠ u) :
    deg s' t' (H.erase b) v = deg s t H v := by
  have ha' : a ∈ H.erase b := mem_erase.2 ⟨hab, ha⟩
  have e1 : inc s t v b + ∑ e ∈ H.erase b, inc s t v e = deg s t H v :=
    add_sum_erase H (inc s t v) hb
  have e2 : inc s t v a + ∑ e ∈ (H.erase b).erase a, inc s t v e = ∑ e ∈ H.erase b, inc s t v e :=
    add_sum_erase _ (inc s t v) ha'
  have e3 : inc s' t' v a + ∑ e ∈ (H.erase b).erase a, inc s' t' v e = deg s' t' (H.erase b) v :=
    add_sum_erase _ (inc s' t' v) ha'
  have e4 : ∑ e ∈ (H.erase b).erase a, inc s' t' v e = ∑ e ∈ (H.erase b).erase a, inc s t v e := by
    apply sum_congr rfl; intro e he
    exact inc_congr (hs' e (mem_of_mem_erase (mem_of_mem_erase he)) (ne_of_mem_erase he))
      (ht' e (mem_of_mem_erase (mem_of_mem_erase he)) (ne_of_mem_erase he))
  have e5 : inc s' t' v a = inc s t v a + inc s t v b := by
    rw [inc_of_ne hau hv, inc_of_ne hbu hv]; simp only [inc, hsa, hta]
  omega

theorem deg_u {s t : E → V} {H : Finset E} {a b : E} {u : V} (ha : a ∈ H) (hb : b ∈ H)
    (hab : a ≠ b) (hau : inc s t u a = 1) (hbu : inc s t u b = 1)
    (hoth : ∀ e ∈ H, e ≠ a → e ≠ b → inc s t u e = 0) : deg s t H u = 2 := by
  have ha' : a ∈ H.erase b := mem_erase.2 ⟨hab, ha⟩
  have e1 : inc s t u b + ∑ e ∈ H.erase b, inc s t u e = deg s t H u :=
    add_sum_erase H (inc s t u) hb
  have e2 : inc s t u a + ∑ e ∈ (H.erase b).erase a, inc s t u e = ∑ e ∈ H.erase b, inc s t u e :=
    add_sum_erase _ (inc s t u) ha'
  have e3 : ∑ e ∈ (H.erase b).erase a, inc s t u e = 0 := by
    apply sum_eq_zero; intro e he
    exact hoth e (mem_of_mem_erase (mem_of_mem_erase he)) (ne_of_mem_erase he)
      (ne_of_mem_erase (mem_of_mem_erase he))
  omega

theorem three_le_deg {s t : E → V} {H : Finset E} {u : V} {a b c : E} (ha : a ∈ H) (hb : b ∈ H)
    (hc : c ∈ H) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : inc s t u a = 1)
    (h2 : inc s t u b = 1) (h3 : inc s t u c = 1) : 3 ≤ deg s t H u := by
  have hsub : ({a, b, c} : Finset E) ⊆ H := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have h : ∑ e ∈ ({a, b, c} : Finset E), inc s t u e ≤ ∑ e ∈ H, inc s t u e :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hE : ∑ e ∈ ({a, b, c} : Finset E), inc s t u e =
      inc s t u a + (inc s t u b + inc s t u c) := by
    rw [sum_insert (by simp [hab, hac]), sum_pair hbc]
  show 3 ≤ ∑ e ∈ H, inc s t u e
  omega

/-! ### Splitting off a vertex preserves Hamiltonicity -/

theorem ham_split {Vs : Finset V} {s t s' t' : E → V} {H : Finset E} {a b : E} {u : V}
    (hWF : ∀ e ∈ H, s e ∈ Vs ∧ t e ∈ Vs)
    (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b)
    (hau : inc s t u a = 1) (hbu : inc s t u b = 1)
    (hoth : ∀ e ∈ H, e ≠ a → e ≠ b → inc s t u e = 0)
    (hs' : ∀ e ∈ H, e ≠ a → s' e = s e) (ht' : ∀ e ∈ H, e ≠ a → t' e = t e)
    (hsa : s' a = other s t u a) (hta : t' a = other s t u b) :
    IsHam Vs s t H ↔ IsHam (Vs.erase u) s' t' (H.erase b) := by
  have hpu : other s t u a ≠ u := other_ne hau
  have hqu : other s t u b ≠ u := other_ne hbu
  have hea := ends_of_inc_one hau
  have heb := ends_of_inc_one hbu
  have ha' : a ∈ H.erase b := mem_erase.2 ⟨hab, ha⟩
  have hpq' : Adj s' t' (H.erase b) (other s t u a) (other s t u b) :=
    ⟨a, ha', Or.inl ⟨hsa, hta⟩⟩
  have hup : Adj s t H u (other s t u a) := ⟨a, ha, hea⟩
  have huq : Adj s t H u (other s t u b) := ⟨b, hb, heb⟩
  have hpV : other s t u a ∈ Vs := by
    rcases hea with ⟨_, h⟩ | ⟨h, _⟩
    · rw [← h]; exact (hWF a ha).2
    · rw [← h]; exact (hWF a ha).1
  have hnt : ∀ e ∈ H, e ≠ a → e ≠ b → s e ≠ u ∧ t e ≠ u := by
    intro e he h1 h2
    have h0 := hoth e he h1 h2
    unfold inc at h0
    constructor
    · intro h; simp [h] at h0
    · intro h; simp [h] at h0
  constructor
  · rintro ⟨hdeg, hcon⟩
    refine ⟨fun v hv => ?_, fun x hx y hy => ?_⟩
    · rw [deg_split ha hb hab hau hbu hs' ht' hsa hta (ne_of_mem_erase hv)]
      exact hdeg v (mem_of_mem_erase hv)
    · have hstep : ∀ y z, Adj s t H y z → Relation.ReflTransGen (Adj s' t' (H.erase b))
          (proj u (other s t u a) y) (proj u (other s t u a) z) := by
        rintro y z ⟨e, he, hyz⟩
        by_cases hea' : e = a
        · rw [hea'] at hyz
          obtain ⟨hy', hz'⟩ := ends_mem hyz hea
          exact rtg_pair (.single hpq') (.single (adj_symm hpq'))
            (Or.inl (proj_of_mem hpu hy')) (Or.inl (proj_of_mem hpu hz'))
        · by_cases heb' : e = b
          · rw [heb'] at hyz
            obtain ⟨hy', hz'⟩ := ends_mem hyz heb
            exact rtg_pair (.single hpq') (.single (adj_symm hpq'))
              (proj_of_mem2 hqu hy') (proj_of_mem2 hqu hz')
          · obtain ⟨h1, h2⟩ := hnt e he hea' heb'
            have hs1 := hs' e he hea'
            have ht1 := ht' e he hea'
            refine .single ⟨e, mem_erase.2 ⟨heb', he⟩, ?_⟩
            rcases hyz with ⟨hy1, hz1⟩ | ⟨hz1, hy1⟩
            · rw [← hy1, ← hz1, proj_ne h1, proj_ne h2]; exact Or.inl ⟨hs1, ht1⟩
            · rw [← hy1, ← hz1, proj_ne h2, proj_ne h1]; exact Or.inr ⟨hs1, ht1⟩
      have := rtg_lift (proj u (other s t u a)) hstep
        (hcon x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
      rwa [proj_ne (ne_of_mem_erase hx), proj_ne (ne_of_mem_erase hy)] at this
  · rintro ⟨hdeg, hcon⟩
    refine ⟨fun v hv => ?_, fun x hx y hy => ?_⟩
    · by_cases hvu : v = u
      · rw [hvu]; exact deg_u ha hb hab hau hbu hoth
      · rw [← deg_split ha hb hab hau hbu hs' ht' hsa hta hvu]
        exact hdeg v (mem_erase.2 ⟨hvu, hv⟩)
    · have hpq : Relation.ReflTransGen (Adj s t H) (other s t u a) (other s t u b) :=
        (Relation.ReflTransGen.single (adj_symm hup)).tail huq
      have hstep : ∀ y z, Adj s' t' (H.erase b) y z →
          Relation.ReflTransGen (Adj s t H) (id y) (id z) := by
        rintro y z ⟨e, he, hyz⟩
        have heH := mem_of_mem_erase he
        by_cases hea' : e = a
        · rw [hea'] at hyz
          have hends : (s' a = other s t u a ∧ t' a = other s t u b) ∨
              (s' a = other s t u b ∧ t' a = other s t u a) := Or.inl ⟨hsa, hta⟩
          obtain ⟨hy', hz'⟩ := ends_mem hyz hends
          exact rtg_pair hpq (rtg_symm hpq) hy' hz'
        · refine .single ⟨e, heH, ?_⟩
          rw [← hs' e heH hea', ← ht' e heH hea']; exact hyz
      have hoff : ∀ w ∈ Vs, Relation.ReflTransGen (Adj s t H) w (proj u (other s t u a) w) ∧
          proj u (other s t u a) w ∈ Vs.erase u := by
        intro w hw
        by_cases hwu : w = u
        · rw [hwu, proj_self]; exact ⟨.single hup, mem_erase.2 ⟨hpu, hpV⟩⟩
        · rw [proj_ne hwu]; exact ⟨.refl, mem_erase.2 ⟨hwu, hw⟩⟩
      obtain ⟨hx1, hx2⟩ := hoff x hx
      obtain ⟨hy1, hy2⟩ := hoff y hy
      have hmid := rtg_lift id hstep (hcon _ hx2 _ hy2)
      exact (hx1.trans hmid).trans (rtg_symm hy1)

/-! ### Loops, counting identities -/

theorem noloop {Vs : Finset V} {Es : Finset E} {s t : E → V} {H0 : Finset E}
    (h2 : 2 ≤ Vs.card) (hWF : WF Vs Es s t) (hH0 : H0 ∈ HP Vs Es s t) :
    ∀ e ∈ Es, s e ≠ t e := by
  intro e he hst
  obtain ⟨-, hA, hB⟩ := mem_HP.1 hH0
  have key : ∀ K : Finset E, IsHam Vs s t K → e ∈ K → False := by
    intro K hK heK
    have hvV : s e ∈ Vs := (hWF e he).1
    have hdeg := hK.1 (s e) hvV
    have hinc : inc s t (s e) e = 2 := by simp [inc, hst]
    have hzero : ∀ f ∈ K, f ≠ e → inc s t (s e) f = 0 := by
      intro f hf hfe
      have h : inc s t (s e) e + ∑ g ∈ K.erase e, inc s t (s e) g = deg s t K (s e) :=
        add_sum_erase K (inc s t (s e)) heK
      have h0 : ∑ g ∈ K.erase e, inc s t (s e) g = 0 := by omega
      exact (sum_eq_zero_iff.1 h0) f (mem_erase.2 ⟨hfe, hf⟩)
    have hstay : ∀ y, Relation.ReflTransGen (Adj s t K) (s e) y → y = s e := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail b c _ hbc ih =>
        subst ih
        obtain ⟨f, hf, hfe⟩ := hbc
        by_cases hfe' : f = e
        · rw [hfe'] at hfe
          rcases hfe with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [← h2]; exact hst.symm
          · exact h1.symm
        · have h0 := hzero f hf hfe'
          unfold inc at h0
          rcases hfe with ⟨h1, _⟩ | ⟨_, h2⟩
          · simp [h1] at h0
          · simp [h2] at h0
    obtain ⟨y, hy, hyv⟩ := exists_ne_mem (by omega : 1 < Vs.card) (s e)
    exact hyv (hstay y (hK.2 (s e) hvV y hy))
  by_cases heH : e ∈ H0
  · exact key H0 hA heH
  · exact key (Es \ H0) hB (mem_sdiff.2 ⟨he, heH⟩)

theorem pc_zero {Vs : Finset V} {Es : Finset E} {s t : E → V} {x y : E} (hx : x ∉ Es) :
    Pc Vs Es s t x y = 0 := by
  rw [Pc, card_eq_zero, filter_eq_empty_iff]
  intro H hH h
  exact hx ((mem_HP.1 hH).1 h.1)

theorem pc_comm {Vs : Finset V} {Es : Finset E} {s t : E → V} {x y : E} :
    Pc Vs Es s t x y = Pc Vs Es s t y x := by
  unfold Pc; congr 1; apply filter_congr; intro H _; exact and_comm

theorem pc_split {Vs : Finset V} {Es : Finset E} {s t : E → V} (x y : E) :
    Pc Vs Es s t x x = Pc Vs Es s t x y + Qc Vs Es s t x y := by
  simp only [Pc, Qc, card_filter, ← sum_add_distrib]
  refine sum_congr rfl (fun H _ => ?_)
  by_cases h1 : x ∈ H <;> by_cases h2 : y ∈ H <;> simp [h1, h2]

/-- The symmetric-difference identity `Q(x,y) = P(x,z) Δ P(z,y)`, in counting form. -/
theorem pc_chain {Vs : Finset V} {Es : Finset E} {s t : E → V} {x y z : E}
    (hx : x ∈ Es) (hy : y ∈ Es) (hz : z ∈ Es) :
    Pc Vs Es s t x x + Pc Vs Es s t x z + Pc Vs Es s t z y =
      Pc Vs Es s t x y + 2 * ∑ H ∈ HP Vs Es s t, (if x ∈ H ∧ (z ∈ H ∨ y ∉ H) then 1 else 0) := by
  have hc : ∑ H ∈ HP Vs Es s t, (if x ∉ H ∧ z ∈ H ∧ y ∈ H then 1 else 0) =
      ∑ H ∈ HP Vs Es s t, (if x ∈ H ∧ z ∉ H ∧ y ∉ H then 1 else 0) := by
    refine sum_nbij' (fun H => Es \ H) (fun H => Es \ H) ?_ ?_ ?_ ?_ ?_
    · intro H hH; exact compl_mem_HP hH
    · intro H hH; exact compl_mem_HP hH
    · intro H hH; exact Finset.sdiff_sdiff_eq_self (mem_HP.1 hH).1
    · intro H hH; exact Finset.sdiff_sdiff_eq_self (mem_HP.1 hH).1
    · intro H _; simp only [mem_sdiff, hx, hy, hz, true_and, not_not]
  have hzy : Pc Vs Es s t z y = ∑ H ∈ HP Vs Es s t, (if x ∈ H ∧ z ∈ H ∧ y ∈ H then 1 else 0) +
      ∑ H ∈ HP Vs Es s t, (if x ∉ H ∧ z ∈ H ∧ y ∈ H then 1 else 0) := by
    rw [Pc, card_filter, ← sum_add_distrib]
    refine sum_congr rfl (fun H _ => ?_)
    by_cases h1 : x ∈ H <;> by_cases h2 : z ∈ H <;> by_cases h3 : y ∈ H <;> simp [h1, h2, h3]
  rw [hzy, hc]
  simp only [Pc, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun H _ => ?_)
  by_cases h1 : x ∈ H <;> by_cases h2 : z ∈ H <;> by_cases h3 : y ∈ H <;> simp [h1, h2, h3]

theorem even_chain {Vs : Finset V} {Es : Finset E} {s t : E → V} {x y z : E}
    (hx : x ∈ Es) (hy : y ∈ Es) (hz : z ∈ Es) (h1 : Even (Pc Vs Es s t x x))
    (h2 : Even (Pc Vs Es s t x z)) (h3 : Even (Pc Vs Es s t z y)) :
    Even (Pc Vs Es s t x y) := by
  have h := pc_chain (Vs := Vs) (s := s) (t := t) hx hy hz
  rw [Nat.even_iff] at h1 h2 h3 ⊢
  omega

theorem even_sum' {ι : Type*} (S : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ S, Even (f i)) :
    Even (∑ i ∈ S, f i) := by
  rw [Nat.even_iff, Finset.sum_nat_mod, Finset.sum_eq_zero (fun i hi => Nat.even_iff.1 (h i hi))]
  rfl

/-- `|P| = Σ_{y at v, y ≠ x} |P(x,y)|` (loopless). -/
theorem pc_self_eq {Vs : Finset V} {Es : Finset E} {s t : E → V}
    (hloop : ∀ e ∈ Es, s e ≠ t e) {x : E} {v : V} (hv : v ∈ Vs) (hxv : s x = v ∨ t x = v) :
    Pc Vs Es s t x x = ∑ y ∈ (star s t Es v).erase x, Pc Vs Es s t x y := by
  unfold Pc
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun H hH => ?_)
  obtain ⟨hsub, hham, -⟩ := mem_HP.1 hH
  by_cases hxH : x ∈ H
  · simp only [hxH, and_self, true_and, ↓reduceIte]
    have h2 : (H.filter (fun e => s e = v ∨ t e = v)).card = 2 := by
      rw [← deg_eq_card (fun e he => hloop e (hsub he))]; exact hham.1 v hv
    have hset : ((star s t Es v).erase x).filter (fun y => y ∈ H) =
        (H.filter (fun e => s e = v ∨ t e = v)).erase x := by
      ext e; simp only [mem_filter, mem_erase, mem_star]
      constructor
      · rintro ⟨⟨hne, _, hev⟩, heH⟩; exact ⟨hne, heH, hev⟩
      · rintro ⟨hne, heH, hev⟩; exact ⟨⟨hne, hsub heH, hev⟩, heH⟩
    have hc : ∑ y ∈ (star s t Es v).erase x, (if y ∈ H then 1 else 0) =
        (((star s t Es v).erase x).filter (fun y => y ∈ H)).card := (card_filter _ _).symm
    have hxF : x ∈ H.filter (fun e => s e = v ∨ t e = v) := mem_filter.2 ⟨hxH, hxv⟩
    have hce := card_erase_of_mem hxF
    rw [hc, hset]
    omega
  · simp [hxH]

/-! ### The 2-vertex graph -/

theorem two_vertex {Vs : Finset V} {Es : Finset E} {s t : E → V} (hcard : Vs.card = 2)
    (hWF : WF Vs Es s t) (hReg : Reg4 Vs Es s t) {x y : E} (hx : x ∈ Es) (hy : y ∈ Es)
    (hxy : x ≠ y) : Even (Qc Vs Es s t x y) := by
  by_cases hD : HP Vs Es s t = ∅
  · simp [Qc, hD]
  obtain ⟨H0, hH0⟩ := nonempty_iff_ne_empty.2 hD
  have hloop := noloop (by omega) hWF hH0
  obtain ⟨v1, v2, h12, hV⟩ := card_eq_two.1 hcard
  have hv1 : v1 ∈ Vs := by rw [hV]; simp
  have htouch : ∀ e ∈ Es, ∀ v ∈ Vs, s e = v ∨ t e = v := by
    intro e he v hv
    have hs := (hWF e he).1
    have ht := (hWF e he).2
    have hne := hloop e he
    rw [hV] at hs ht hv
    simp only [mem_insert, mem_singleton] at hs ht hv
    rcases hv with rfl | rfl <;> rcases hs with h | h <;> rcases ht with h' | h' <;>
      first
        | exact Or.inl h
        | exact Or.inr h'
        | exact absurd (h.trans h'.symm) hne
  have hdeg : ∀ K ⊆ Es, ∀ v ∈ Vs, deg s t K v = K.card := by
    intro K hK v hv
    rw [deg_eq_card (fun e he => hloop e (hK he)),
      filter_true_of_mem (fun e he => htouch e (hK he) v hv)]
  have hEs : Es.card = 4 := by
    have := hReg v1 hv1
    rwa [hdeg Es (Subset.refl _) v1 hv1] at this
  have hham : ∀ K ⊆ Es, IsHam Vs s t K ↔ K.card = 2 := by
    intro K hK
    constructor
    · intro h; exact (hdeg K hK v1 hv1).symm.trans (h.1 v1 hv1)
    · intro h
      refine ⟨fun v hv => (hdeg K hK v hv).trans h, ?_⟩
      obtain ⟨e, he⟩ : K.Nonempty := by rw [← card_pos, h]; norm_num
      have hadj : Adj s t K (s e) (t e) := adj_mem he
      intro a ha b hb
      have hse := (hWF e (hK he)).1
      have hte := (hWF e (hK he)).2
      have hne := hloop e (hK he)
      rw [hV] at ha hb hse hte
      simp only [mem_insert, mem_singleton] at ha hb hse hte
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact .refl
      · rcases hse with h | h <;> rcases hte with h' | h'
        · exact absurd (h.trans h'.symm) hne
        · rw [← h, ← h']; exact .single hadj
        · rw [← h, ← h']; exact .single (adj_symm hadj)
        · exact absurd (h.trans h'.symm) hne
      · rcases hse with h | h <;> rcases hte with h' | h'
        · exact absurd (h.trans h'.symm) hne
        · rw [← h, ← h']; exact .single (adj_symm hadj)
        · rw [← h, ← h']; exact .single hadj
        · exact absurd (h.trans h'.symm) hne
      · exact .refl
  have hQ : (HP Vs Es s t).filter (fun H => x ∈ H ∧ y ∉ H) =
      ((Es.erase x).erase y).image (fun w => ({x, w} : Finset E)) := by
    ext H
    simp only [mem_filter, mem_image, mem_HP]
    constructor
    · rintro ⟨⟨hsub, hH, -⟩, hxH, hyH⟩
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 ((hham H hsub).1 hH)
      rw [mem_insert, mem_singleton] at hxH
      rw [mem_insert, mem_singleton, not_or] at hyH
      rcases hxH with hxa | hxb
      · refine ⟨b, mem_erase.2 ⟨fun h => hyH.2 h.symm,
          mem_erase.2 ⟨fun h => hab (hxa.symm.trans h.symm), hsub (by simp)⟩⟩, ?_⟩
        rw [hxa]
      · refine ⟨a, mem_erase.2 ⟨fun h => hyH.1 h.symm,
          mem_erase.2 ⟨fun h => hab (h.trans hxb), hsub (by simp)⟩⟩, ?_⟩
        rw [hxb, pair_comm]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hwy, hw'⟩ := mem_erase.1 hw
      obtain ⟨hwx, hwE⟩ := mem_erase.1 hw'
      have hsub : ({x, w} : Finset E) ⊆ Es := by
        intro e he
        rw [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact hx
        · exact hwE
      have hc2 : ({x, w} : Finset E).card = 2 := card_pair (Ne.symm hwx)
      have hcc : (Es \ {x, w}).card = 2 := by
        have := card_sdiff_add_card_eq_card hsub; omega
      refine ⟨⟨hsub, (hham _ hsub).2 hc2, (hham _ sdiff_subset).2 hcc⟩, by simp, ?_⟩
      show y ∉ ({x, w} : Finset E)
      rw [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm hxy, Ne.symm hwy⟩
  have hinj : Set.InjOn (fun w => ({x, w} : Finset E)) ↑((Es.erase x).erase y) := by
    intro w1 hw1 w2 _ h
    simp only at h
    have hw1x : w1 ≠ x := ne_of_mem_erase (mem_of_mem_erase (mem_coe.1 hw1))
    have hm : w1 ∈ ({x, w2} : Finset E) := by rw [← h]; simp
    rw [mem_insert, mem_singleton] at hm
    exact hm.resolve_left hw1x
  have hcardE : ((Es.erase x).erase y).card = 2 := by
    have a := card_erase_of_mem (mem_erase.2 ⟨Ne.symm hxy, hy⟩ : y ∈ Es.erase x)
    have b := card_erase_of_mem hx
    omega
  unfold Qc
  rw [hQ, card_image_of_injOn hinj, hcardE]
  exact even_two

/-! ### Theorem 2.1 by induction on the number of vertices -/

/-- Theorem 2.1 for graphs on `n` vertices. -/
def Good (V : Type*) (E : Type*) (n : ℕ) : Prop :=
  ∀ (Vs : Finset V) (Es : Finset E) (s t : E → V), Vs.card = n → WF Vs Es s t →
    Reg4 Vs Es s t → ∀ x y, Even (Pc Vs Es s t x y)

theorem compl_erase {Es H : Finset E} {b c : E} (hb : b ∈ H) :
    ((Es.erase b).erase c) \ (H.erase b) = (Es \ H).erase c := by
  ext e; simp only [mem_sdiff, mem_erase]
  by_cases a1 : e = b
  · subst a1; simp [hb]
  · simp [a1, and_assoc]

theorem compl_insert {Es H : Finset E} {b c : E} :
    (Es \ insert b H).erase c = ((Es.erase b).erase c) \ H := by
  ext e; simp only [mem_sdiff, mem_erase, mem_insert]
  by_cases a1 : e = b
  · subst a1; simp
  · simp [a1, and_assoc]

/-- Step 1 (Thomason): for edges `z₁ ≠ z₂` at a common vertex, `|P(z₁,z₂)|` is even. -/
theorem step1 {n : ℕ} (hn : 2 ≤ n) (IH : 3 ≤ n → Good V E n)
    {Vs : Finset V} {Es : Finset E} {s t : E → V} (hcard : Vs.card = n + 1)
    (hWF : WF Vs Es s t) (hReg : Reg4 Vs Es s t) (hloop : ∀ e ∈ Es, s e ≠ t e)
    {u : V} (hu : u ∈ Vs) {z1 z2 : E} (hz1 : z1 ∈ Es) (hz2 : z2 ∈ Es) (h12 : z1 ≠ z2)
    (hz1u : s z1 = u ∨ t z1 = u) (hz2u : s z2 = u ∨ t z2 = u) :
    Even (Pc Vs Es s t z1 z2) := by
  -- the four edges at `u`
  have hI : (star s t Es u).card = 4 := by
    rw [star, ← deg_eq_card hloop]; exact hReg u hu
  have hz1I : z1 ∈ star s t Es u := mem_star.2 ⟨hz1, hz1u⟩
  have hz2I : z2 ∈ (star s t Es u).erase z1 := mem_erase.2 ⟨h12.symm, mem_star.2 ⟨hz2, hz2u⟩⟩
  have hJ : (((star s t Es u).erase z1).erase z2).card = 2 := by
    have a := card_erase_of_mem hz2I
    have b := card_erase_of_mem hz1I
    omega
  obtain ⟨w1, w2, hw12, hJeq⟩ := card_eq_two.1 hJ
  have unpack : ∀ w ∈ ((star s t Es u).erase z1).erase z2,
      w ≠ z2 ∧ w ≠ z1 ∧ w ∈ Es ∧ (s w = u ∨ t w = u) := by
    intro w hw
    obtain ⟨h1, hw⟩ := mem_erase.1 hw
    obtain ⟨h2, hw⟩ := mem_erase.1 hw
    obtain ⟨h3, h4⟩ := mem_star.1 hw
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨hw1z2, hw1z1, hw1, hw1u⟩ := unpack w1 (by rw [hJeq]; simp)
  obtain ⟨hw2z2, hw2z1, hw2, hw2u⟩ := unpack w2 (by rw [hJeq]; simp)
  have hall : ∀ e ∈ Es, (s e = u ∨ t e = u) → e = z1 ∨ e = z2 ∨ e = w1 ∨ e = w2 := by
    intro e he heu
    by_cases h1 : e = z1
    · exact Or.inl h1
    by_cases h2 : e = z2
    · exact Or.inr (Or.inl h2)
    have hm : e ∈ ((star s t Es u).erase z1).erase z2 :=
      mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, mem_star.2 ⟨he, heu⟩⟩⟩
    rw [hJeq, mem_insert, mem_singleton] at hm
    exact Or.inr (Or.inr hm)
  have inc1 : ∀ e ∈ Es, (s e = u ∨ t e = u) → inc s t u e = 1 :=
    fun e he h => inc_one (hloop e he) h
  have othV : ∀ e ∈ Es, (s e = u ∨ t e = u) → other s t u e ∈ Vs.erase u := by
    intro e he h
    have h1 := inc1 e he h
    refine mem_erase.2 ⟨other_ne h1, ?_⟩
    rcases ends_of_inc_one h1 with ⟨_, h2⟩ | ⟨h2, _⟩
    · rw [← h2]; exact (hWF e he).2
    · rw [← h2]; exact (hWF e he).1
  -- the split graph `G'`
  obtain ⟨s1, hs1⟩ : ∃ f : E → V, f = fun e => if e = z1 then other s t u z1 else s e := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ f : E → V, f = fun e => if e = z1 then other s t u z2 else t e := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ f : E → V, f = fun e =>
      if e = z1 then other s t u z1 else if e = w1 then other s t u w1 else s e := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ f : E → V, f = fun e =>
      if e = z1 then other s t u z2 else if e = w1 then other s t u w2 else t e := ⟨_, rfl⟩
  have hs1z1 : s1 z1 = other s t u z1 := by rw [hs1]; simp
  have ht1z1 : t1 z1 = other s t u z2 := by rw [ht1]; simp
  have hs1e : ∀ e, e ≠ z1 → s1 e = s e := by intro e h; rw [hs1]; simp [h]
  have ht1e : ∀ e, e ≠ z1 → t1 e = t e := by intro e h; rw [ht1]; simp [h]
  have hs2z1 : s2 z1 = other s t u z1 := by rw [hs2]; simp
  have ht2z1 : t2 z1 = other s t u z2 := by rw [ht2]; simp
  have hs2w1 : s2 w1 = other s t u w1 := by rw [hs2]; simp [hw1z1]
  have ht2w1 : t2 w1 = other s t u w2 := by rw [ht2]; simp [hw1z1]
  have hs2e : ∀ e, e ≠ z1 → e ≠ w1 → s2 e = s e := by intro e h h'; rw [hs2]; simp [h, h']
  have ht2e : ∀ e, e ≠ z1 → e ≠ w1 → t2 e = t e := by intro e h h'; rw [ht2]; simp [h, h']
  have hs21 : ∀ e, e ≠ w1 → s2 e = s1 e := by
    intro e h; rw [hs2, hs1]; by_cases h' : e = z1 <;> simp [h, h']
  have ht21 : ∀ e, e ≠ w1 → t2 e = t1 e := by
    intro e h; rw [ht2, ht1]; by_cases h' : e = z1 <;> simp [h, h']
  have hcard' : (Vs.erase u).card = n := by
    have := card_erase_of_mem hu; omega
  have hwf' : WF (Vs.erase u) ((Es.erase z2).erase w2) s2 t2 := by
    intro e he
    have heEs : e ∈ Es := mem_of_mem_erase (mem_of_mem_erase he)
    have he2 : e ≠ w2 := ne_of_mem_erase he
    have he1 : e ≠ z2 := ne_of_mem_erase (mem_of_mem_erase he)
    by_cases ha : e = z1
    · rw [ha, hs2z1, ht2z1]; exact ⟨othV z1 hz1 hz1u, othV z2 hz2 hz2u⟩
    by_cases hb : e = w1
    · rw [hb, hs2w1, ht2w1]; exact ⟨othV w1 hw1 hw1u, othV w2 hw2 hw2u⟩
    have hnt : ¬(s e = u ∨ t e = u) := by
      intro h
      rcases hall e heEs h with h | h | h | h
      · exact ha h
      · exact he1 h
      · exact hb h
      · exact he2 h
    push_neg at hnt
    rw [hs2e e ha hb, ht2e e ha hb]
    exact ⟨mem_erase.2 ⟨hnt.1, (hWF e heEs).1⟩, mem_erase.2 ⟨hnt.2, (hWF e heEs).2⟩⟩
  have hreg' : Reg4 (Vs.erase u) ((Es.erase z2).erase w2) s2 t2 := by
    intro v hv
    have hvu : v ≠ u := ne_of_mem_erase hv
    have d1 : deg s1 t1 (Es.erase z2) v = deg s t Es v :=
      deg_split hz1 hz2 h12 (inc1 z1 hz1 hz1u) (inc1 z2 hz2 hz2u)
        (fun e _ he => hs1e e he) (fun e _ he => ht1e e he) hs1z1 ht1z1 hvu
    have hw1' : w1 ∈ Es.erase z2 := mem_erase.2 ⟨hw1z2, hw1⟩
    have hw2' : w2 ∈ Es.erase z2 := mem_erase.2 ⟨hw2z2, hw2⟩
    have i1 : inc s1 t1 u w1 = 1 := by
      rw [inc_congr (hs1e w1 hw1z1) (ht1e w1 hw1z1)]; exact inc1 w1 hw1 hw1u
    have i2 : inc s1 t1 u w2 = 1 := by
      rw [inc_congr (hs1e w2 hw2z1) (ht1e w2 hw2z1)]; exact inc1 w2 hw2 hw2u
    have o1 : other s1 t1 u w1 = other s t u w1 := other_congr (hs1e w1 hw1z1) (ht1e w1 hw1z1)
    have o2 : other s1 t1 u w2 = other s t u w2 := other_congr (hs1e w2 hw2z1) (ht1e w2 hw2z1)
    have d2 : deg s2 t2 ((Es.erase z2).erase w2) v = deg s1 t1 (Es.erase z2) v :=
      deg_split hw1' hw2' hw12 i1 i2 (fun e _ he => hs21 e he) (fun e _ he => ht21 e he)
        (by rw [hs2w1, o1]) (by rw [ht2w1, o2]) hvu
    rw [d2, d1]; exact hReg v (mem_of_mem_erase hv)
  -- splitting a Hamilton cycle through `z₁ z₂`, or through `w₁ w₂`
  have splitH : ∀ H ⊆ Es, z1 ∈ H → z2 ∈ H → w1 ∉ H → w2 ∉ H →
      (IsHam Vs s t H ↔ IsHam (Vs.erase u) s2 t2 (H.erase z2)) := by
    intro H hH h1 h2 h3 h4
    refine ham_split (fun e he => hWF e (hH he)) h1 h2 h12 (inc1 z1 hz1 hz1u)
      (inc1 z2 hz2 hz2u) ?_ ?_ ?_ hs2z1 ht2z1
    · intro e he hea heb
      apply inc_zero
      intro hte
      rcases hall e (hH he) hte with h | h | h | h
      · exact hea h
      · exact heb h
      · exact h3 (h ▸ he)
      · exact h4 (h ▸ he)
    · intro e he hea; exact hs2e e hea (fun h => h3 (h ▸ he))
    · intro e he hea; exact ht2e e hea (fun h => h3 (h ▸ he))
  have splitC : ∀ K ⊆ Es, w1 ∈ K → w2 ∈ K → z1 ∉ K → z2 ∉ K →
      (IsHam Vs s t K ↔ IsHam (Vs.erase u) s2 t2 (K.erase w2)) := by
    intro K hK h1 h2 h3 h4
    refine ham_split (fun e he => hWF e (hK he)) h1 h2 hw12 (inc1 w1 hw1 hw1u)
      (inc1 w2 hw2 hw2u) ?_ ?_ ?_ hs2w1 ht2w1
    · intro e he hea heb
      apply inc_zero
      intro hte
      rcases hall e (hK he) hte with h | h | h | h
      · exact h3 (h ▸ he)
      · exact h4 (h ▸ he)
      · exact hea h
      · exact heb h
    · intro e he hea; exact hs2e e (fun h => h3 (h ▸ he)) hea
    · intro e he hea; exact ht2e e (fun h => h3 (h ▸ he)) hea
  -- Claim A: `|P(z₁,z₂)| = |Q'(z,z̄)|`
  have hA : Pc Vs Es s t z1 z2 = Qc (Vs.erase u) ((Es.erase z2).erase w2) s2 t2 z1 w1 := by
    unfold Pc Qc
    refine card_bij' (fun H _ => H.erase z2) (fun H _ => insert z2 H) ?_ ?_ ?_ ?_
    · intro H hH
      obtain ⟨hHP, hz1H, hz2H⟩ := mem_filter.1 hH
      obtain ⟨hsub, hham, hhamc⟩ := mem_HP.1 hHP
      have hdeg := hham.1 u hu
      have hw1H : w1 ∉ H := by
        intro hw
        have := three_le_deg hz1H hz2H hw h12 hw1z1.symm hw1z2.symm (inc1 z1 hz1 hz1u)
          (inc1 z2 hz2 hz2u) (inc1 w1 hw1 hw1u)
        omega
      have hw2H : w2 ∉ H := by
        intro hw
        have := three_le_deg hz1H hz2H hw h12 hw2z1.symm hw2z2.symm (inc1 z1 hz1 hz1u)
          (inc1 z2 hz2 hz2u) (inc1 w2 hw2 hw2u)
        omega
      refine mem_filter.2 ⟨mem_HP.2 ⟨?_, (splitH H hsub hz1H hz2H hw1H hw2H).1 hham, ?_⟩,
        mem_erase.2 ⟨h12, hz1H⟩, fun h => hw1H (mem_of_mem_erase h)⟩
      · intro e he
        exact mem_erase.2 ⟨fun h => hw2H (h ▸ mem_of_mem_erase he),
          mem_erase.2 ⟨ne_of_mem_erase he, hsub (mem_of_mem_erase he)⟩⟩
      · rw [compl_erase hz2H]
        exact (splitC (Es \ H) sdiff_subset (mem_sdiff.2 ⟨hw1, hw1H⟩) (mem_sdiff.2 ⟨hw2, hw2H⟩)
          (fun h => (mem_sdiff.1 h).2 hz1H) (fun h => (mem_sdiff.1 h).2 hz2H)).1 hhamc
    · intro H' hH'
      obtain ⟨hHP', hz1H', hw1H'⟩ := mem_filter.1 hH'
      obtain ⟨hsub', hham', hhamc'⟩ := mem_HP.1 hHP'
      have hz2H' : z2 ∉ H' := fun h => ne_of_mem_erase (mem_of_mem_erase (hsub' h)) rfl
      have hw2H' : w2 ∉ H' := fun h => ne_of_mem_erase (hsub' h) rfl
      have hsubE : insert z2 H' ⊆ Es := by
        intro e he
        rcases mem_insert.1 he with rfl | he
        · exact hz2
        · exact mem_of_mem_erase (mem_of_mem_erase (hsub' he))
      have hw1n : w1 ∉ insert z2 H' := by
        rw [mem_insert]; rintro (h | h)
        · exact hw1z2 h
        · exact hw1H' h
      have hw2n : w2 ∉ insert z2 H' := by
        rw [mem_insert]; rintro (h | h)
        · exact hw2z2 h
        · exact hw2H' h
      have hz1in : z1 ∈ insert z2 H' := mem_insert_of_mem hz1H'
      have hz2in : z2 ∈ insert z2 H' := mem_insert_self _ _
      have hsp := splitH (insert z2 H') hsubE hz1in hz2in hw1n hw2n
      rw [erase_insert hz2H'] at hsp
      have hspc := splitC (Es \ insert z2 H') sdiff_subset (mem_sdiff.2 ⟨hw1, hw1n⟩)
        (mem_sdiff.2 ⟨hw2, hw2n⟩) (fun h => (mem_sdiff.1 h).2 hz1in)
        (fun h => (mem_sdiff.1 h).2 hz2in)
      rw [compl_insert] at hspc
      exact mem_filter.2 ⟨mem_HP.2 ⟨hsubE, hsp.2 hham', hspc.2 hhamc'⟩, hz1in, hz2in⟩
    · intro H hH
      exact insert_erase (mem_filter.1 hH).2.2
    · intro H' hH'
      have hz2H' : z2 ∉ H' := fun h =>
        ne_of_mem_erase (mem_of_mem_erase ((mem_HP.1 (mem_filter.1 hH').1).1 h)) rfl
      exact erase_insert hz2H'
  -- Claim B: `|Q'(z,z̄)|` is even
  rw [hA]
  have hz1' : z1 ∈ (Es.erase z2).erase w2 :=
    mem_erase.2 ⟨fun h => hw2z1 h.symm, mem_erase.2 ⟨h12, hz1⟩⟩
  have hw1'' : w1 ∈ (Es.erase z2).erase w2 := mem_erase.2 ⟨hw12, mem_erase.2 ⟨hw1z2, hw1⟩⟩
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · exact two_vertex (by omega) hwf' hreg' hz1' hw1'' (fun h => hw1z1 h.symm)
  · have hG := IH hge _ _ _ _ hcard' hwf' hreg'
    have hsplit := pc_split (Vs := Vs.erase u) (Es := (Es.erase z2).erase w2) (s := s2)
      (t := t2) z1 w1
    have e1 := hG z1 z1
    have e2 := hG z1 w1
    rw [Nat.even_iff] at e1 e2 ⊢
    omega

theorem good (n : ℕ) : 3 ≤ n → Good V E n := by
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn Vs Es s t hcard hWF hReg x y
    by_cases hD : HP Vs Es s t = ∅
    · simp [Pc, hD]
    obtain ⟨H0, hH0⟩ := nonempty_iff_ne_empty.2 hD
    have hloop := noloop (by omega) hWF hH0
    have S1 : ∀ u ∈ Vs, ∀ z1 ∈ Es, ∀ z2 ∈ Es, z1 ≠ z2 → (s z1 = u ∨ t z1 = u) →
        (s z2 = u ∨ t z2 = u) → Even (Pc Vs Es s t z1 z2) :=
      fun u hu z1 hz1 z2 hz2 h12 h1 h2 =>
        step1 (by omega) ih hcard hWF hReg hloop hu hz1 hz2 h12 h1 h2
    have S2 : ∀ x ∈ Es, Even (Pc Vs Es s t x x) := by
      intro x hx
      have hv : s x ∈ Vs := (hWF x hx).1
      rw [pc_self_eq hloop hv (Or.inl rfl)]
      apply even_sum'
      intro y hy
      obtain ⟨hyx, hy'⟩ := mem_erase.1 hy
      obtain ⟨hyEs, hyv⟩ := mem_star.1 hy'
      exact S1 (s x) hv x hx y hyEs (Ne.symm hyx) (Or.inl rfl) hyv
    have S12 : ∀ u ∈ Vs, ∀ z1 ∈ Es, ∀ z2 ∈ Es, (s z1 = u ∨ t z1 = u) →
        (s z2 = u ∨ t z2 = u) → Even (Pc Vs Es s t z1 z2) := by
      intro u hu z1 hz1 z2 hz2 h1 h2
      by_cases h12 : z1 = z2
      · rw [h12]; exact S2 z2 hz2
      · exact S1 u hu z1 hz1 z2 hz2 h12 h1 h2
    by_cases hx : x ∉ Es
    · rw [pc_zero hx]; exact ⟨0, rfl⟩
    rw [not_not] at hx
    by_cases hy : y ∉ Es
    · rw [pc_comm, pc_zero hy]; exact ⟨0, rfl⟩
    rw [not_not] at hy
    obtain ⟨hsub0, hham0, -⟩ := mem_HP.1 hH0
    have hreach : ∀ w, Relation.ReflTransGen (Adj s t H0) (s x) w →
        ∀ e ∈ Es, (s e = w ∨ t e = w) → Even (Pc Vs Es s t x e) := by
      intro w hw
      induction hw with
      | refl =>
        intro e he hte
        exact S12 (s x) (hWF x hx).1 x hx e he (Or.inl rfl) hte
      | @tail b c _ hbc ih' =>
        intro e he hte
        obtain ⟨f, hf, hfe⟩ := hbc
        have hfE : f ∈ Es := hsub0 hf
        have hfb : s f = b ∨ t f = b := by
          rcases hfe with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl h1
          · exact Or.inr h2
        have hfc : s f = c ∨ t f = c := by
          rcases hfe with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2
          · exact Or.inl h1
        have hcV : c ∈ Vs := by
          rcases hfc with h | h
          · rw [← h]; exact (hWF f hfE).1
          · rw [← h]; exact (hWF f hfE).2
        exact even_chain hx he hfE (S2 x hx) (ih' f hfE hfb) (S12 c hcV f hfE e he hfc hte)
    exact hreach (s y) (hham0.2 (s x) (hWF x hx).1 (s y) (hWF y hy).1) y hy (Or.inl rfl)

/-- **Thomason 1978, Theorem 2.1.** In a 4-regular multigraph with at least 3 vertices, for any
two edges `x, y` the number of Hamilton pairs in which `x` and `y` lie in the same cycle is even. -/
theorem thomason {Vs : Finset V} {Es : Finset E} {s t : E → V} (h3 : 3 ≤ Vs.card)
    (hWF : WF Vs Es s t) (hReg : Reg4 Vs Es s t) (x y : E) : Even (Pc Vs Es s t x y) :=
  good Vs.card h3 Vs Es s t rfl hWF hReg x y

/-- **Long Theorem 3.1** (`≥ 3` vertices): a Hamilton decomposition `{H₀, Es \ H₀}` of a
4-regular multigraph is not the only one. -/
theorem second_decomposition {Vs : Finset V} {Es : Finset E} {s t : E → V} (h3 : 3 ≤ Vs.card)
    (hWF : WF Vs Es s t) (hReg : Reg4 Vs Es s t) {H0 : Finset E} (hH0 : H0 ∈ HP Vs Es s t) :
    ∃ H1 ∈ HP Vs Es s t, H1 ≠ H0 ∧ H1 ≠ Es \ H0 := by
  obtain ⟨v, hv⟩ : Vs.Nonempty := card_pos.1 (by omega)
  have hdeg := (mem_HP.1 hH0).2.1.1 v hv
  obtain ⟨x, hx⟩ : H0.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp [deg] at hdeg
  have hev := thomason h3 hWF hReg x x
  have hmem : H0 ∈ (HP Vs Es s t).filter (fun H => x ∈ H ∧ x ∈ H) := mem_filter.2 ⟨hH0, hx, hx⟩
  have hpos : 0 < ((HP Vs Es s t).filter (fun H => x ∈ H ∧ x ∈ H)).card := card_pos.2 ⟨H0, hmem⟩
  have h2 : 1 < ((HP Vs Es s t).filter (fun H => x ∈ H ∧ x ∈ H)).card := by
    rw [Nat.even_iff] at hev; unfold Pc at hev; omega
  obtain ⟨H1, hH1, hne⟩ := exists_ne_mem h2 H0
  obtain ⟨hH1P, hxH1, -⟩ := mem_filter.1 hH1
  refine ⟨H1, hH1P, hne, ?_⟩
  rintro rfl
  exact (mem_sdiff.1 hxH1).2 hx

end

end Alspach.Thomason
