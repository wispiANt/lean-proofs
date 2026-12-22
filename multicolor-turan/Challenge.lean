module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Conjecture 1.8 of Cheng, Gerbner and Zhang is false

Source: Xin Cheng, Dániel Gerbner, Yahui Zhang, *Multicolor hypergraph Turán problems*,
arXiv:2611.40048v1, 29 November 2026, Conjecture 1.8, page 4.

This file is self-contained apart from Mathlib. It states the conjecture and its negation, together
with the stronger facts about the triple system `F₀ = {123, 124, 345, 356}` that give it.
-/

namespace MulticolorTuran

/-- An `r`-uniform hypergraph (`r`-graph) on the vertex set `V`, given by its finite set of
hyperedges, each with exactly `r` vertices. -/
@[ext] structure RGraph (r : ℕ) (V : Type*) where
  /-- The hyperedges. -/
  edges : Finset (Finset V)
  /-- Every hyperedge has `r` vertices. -/
  card_eq : ∀ e ∈ edges, e.card = r

/-- `H` contains a copy of `F`: an injective vertex map takes every hyperedge of `F` to a
hyperedge of `H`. -/
def Contains {r : ℕ} {V W : Type*} (H : RGraph r V) (F : RGraph r W) : Prop :=
  ∃ φ : W ↪ V, ∀ e ∈ F.edges, e.map φ ∈ H.edges

/-- The collection `G 0, …, G (k - 1)` of `r`-graphs on `V` contains a rainbow copy of `F`: a copy
`φ` of `F` together with an assignment `c` of a member of the collection to each hyperedge of the
copy, such that the member contains that hyperedge and distinct hyperedges are assigned distinct
members. -/
def ContainsRainbow {r k : ℕ} {V W : Type*} (G : Fin k → RGraph r V) (F : RGraph r W) : Prop :=
  ∃ (φ : W ↪ V) (c : {e // e ∈ F.edges} → Fin k),
    Function.Injective c ∧ ∀ e, e.1.map φ ∈ (G (c e)).edges

/-- The Turán number `exʳ(n, 𝓕)`: the largest number of hyperedges in an `r`-graph on `n` vertices
that contains no member of the family `𝓕`. -/
noncomputable def ex {r : ℕ} {W : Type*} (n : ℕ) (𝓕 : Set (RGraph r W)) : ℕ :=
  sSup {N | ∃ H : RGraph r (Fin n), (∀ F ∈ 𝓕, ¬ Contains H F) ∧ H.edges.card = N}

/-- The multicolor Turán number `exʳₖ(n, 𝓕)`: the largest total number of hyperedges in a
collection of `k` `r`-graphs on one set of `n` vertices without a rainbow copy of any member
of `𝓕`. -/
noncomputable def exk {r : ℕ} {W : Type*} (k n : ℕ) (𝓕 : Set (RGraph r W)) : ℕ :=
  sSup {N | ∃ G : Fin k → RGraph r (Fin n),
    (∀ F ∈ 𝓕, ¬ ContainsRainbow G F) ∧ ∑ i, (G i).edges.card = N}

/-- The family `F(1)` of all hypergraphs obtained from `F` by deleting one hyperedge. -/
def deleteOne {r : ℕ} {W : Type*} [DecidableEq W] (F : RGraph r W) : Set (RGraph r W) :=
  {F' | ∃ e ∈ F.edges, F'.edges = F.edges.erase e}

/-- Statement (i) of Conjecture 1.8: there is a `k₀` such that for every `k ≥ k₀` we have
`exʳₖ(n, F) = k exʳ(n, F)` for all sufficiently large `n`. -/
def StatementI {r : ℕ} {W : Type*} (F : RGraph r W) : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ n₀ : ℕ, ∀ n ≥ n₀, exk k n {F} = k * ex n {F}

/-- Statement (ii) of Conjecture 1.8: there is a constant `c > 0` such that
`exʳ(n, F(1)) ≤ exʳ(n, F) - c nʳ` for all sufficiently large `n`. -/
def StatementII {r : ℕ} {W : Type*} [DecidableEq W] (F : RGraph r W) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (ex n (deleteOne F) : ℝ) ≤ (ex n {F} : ℝ) - c * (n : ℝ) ^ r

/-- Conjecture 1.8 of Cheng, Gerbner and Zhang for uniformity `r`: statements (i) and (ii) are
equivalent for every finite `r`-graph `F`.  Only `F` with at least two hyperedges are considered,
which leaves out the degenerate cases and makes the conjecture weaker than the printed one. -/
def Conjecture18For (r : ℕ) : Prop :=
  ∀ (m : ℕ) (F : RGraph r (Fin m)), 2 ≤ F.edges.card → (StatementI F ↔ StatementII F)

/-- Conjecture 1.8 of Cheng, Gerbner and Zhang, *Multicolor hypergraph Turán problems*,
arXiv:2611.40048v1, page 4, for every uniformity `r ≥ 2`. -/
def Conjecture18 : Prop := ∀ r ≥ 2, Conjecture18For r

/-- The triple system `{123, 124, 345, 356}` on six points, written on `{0, …, 5}`. -/
def F₀ : RGraph 3 (Fin 6) where
  edges := {{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {2, 4, 5}}
  card_eq := by decide

/-- **Strong form.** For every `k ≥ 1` and every `n ≥ 216 k`,
`ex³ₖ(n, F₀) ≥ k ex³(n, F₀) + n³ / 108`. -/
theorem exk_F₀_gap (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : 216 * k ≤ n) :
    (k : ℝ) * ex n {F₀} + 1 / 108 * (n : ℝ) ^ 3 ≤ exk k n {F₀} := by
  sorry

/-- Statement (ii) of Conjecture 1.8 holds for `F₀`. -/
theorem statementII_F₀ : StatementII F₀ := by
  sorry

/-- Statement (i) of Conjecture 1.8 fails for `F₀`. -/
theorem not_statementI_F₀ : ¬ StatementI F₀ := by
  sorry

/-- Conjecture 1.8 fails for `r = 3`. -/
theorem not_conjecture18For_three : ¬ Conjecture18For 3 := by
  sorry

/-- **Conjecture 1.8 is false.** -/
theorem not_conjecture18 : ¬ Conjecture18 := by
  sorry

end MulticolorTuran
