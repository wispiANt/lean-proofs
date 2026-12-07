module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Tuza

/-- A loopless directed multigraph. Distinct arcs can have the same endpoints. -/
structure Digraph (V E : Type*) where
  tail : E → V
  head : E → V
  loopless : ∀ e, tail e ≠ head e

open scoped BigOperators

section

variable {V E : Type*}

theorem Digraph.cycle_distinct (G : Digraph V E) {a b c : E}
    (h₁ : G.head a = G.tail b) (h₂ : G.head b = G.tail c) (h₃ : G.head c = G.tail a) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  constructor
  · rintro rfl
    exact G.loopless a h₁.symm
  constructor
  · rintro rfl
    exact G.loopless b h₂.symm
  · rintro rfl
    exact G.loopless c h₃.symm

variable [DecidableEq E]

/-- An arc set is a directed triangle iff its three arcs can be put in cyclic order.
The no-loop condition implies that the three vertices and three arcs are distinct. -/
def Digraph.IsTriangle (G : Digraph V E) (C : Finset E) : Prop :=
  ∃ a b c : E, C = {a, b, c} ∧ G.head a = G.tail b ∧
    G.head b = G.tail c ∧ G.head c = G.tail a

/-- Each directed triangle appears once, independent of its starting vertex. -/
abbrev Digraph.Triangle (G : Digraph V E) := {C : Finset E // G.IsTriangle C}

noncomputable instance (G : Digraph V E) [Fintype E] : Fintype G.Triangle :=
  Fintype.ofFinite _

/-- An arc set meets every cyclic triangle. -/
def Digraph.Covers (G : Digraph V E) (F : Finset E) : Prop :=
  ∀ C : G.Triangle, ∃ e ∈ C.val, e ∈ F

/-- Arc-triangle incidence, as a real coefficient of the packing program. -/
def Digraph.incidence (G : Digraph V E) (e : E) (C : G.Triangle) : ℝ :=
  if e ∈ C.val then 1 else 0

/-- Fractional packings are nonnegative and consume no more than each arc's capacity. -/
def Digraph.Feasible (G : Digraph V E) [Fintype E] (w : E → ℝ) (x : G.Triangle → ℝ) : Prop :=
  (∀ C, 0 ≤ x C) ∧ ∀ e, ∑ C, G.incidence e C * x C ≤ w e

/-- An attained maximum of the fractional triangle packing linear program. -/
def Digraph.IsMaximum (G : Digraph V E) [Fintype E] (w : E → ℝ) (x : G.Triangle → ℝ) : Prop :=
  G.Feasible w x ∧ ∀ q, G.Feasible w q → (∑ C, q C) ≤ ∑ C, x C

end

section

universe u v

/-- **Weighted cyclic triangle covering bound.** The minimum weight of an arc set
meeting every directed triangle is at most 7/4 times the maximum value of the
fractional packing LP with capacities `w`. Both optima are attained. -/
def WeightedBound : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Digraph V E) (w : E → ℝ), (∀ e, 0 ≤ w e) →
      ∃ (x : G.Triangle → ℝ) (F : Finset E),
        G.IsMaximum w x ∧ G.Covers F ∧
        (∀ F' : Finset E, G.Covers F' → (∑ e ∈ F, w e) ≤ ∑ e ∈ F', w e) ∧
        (∑ e ∈ F, w e) ≤ (7 / 4) * ∑ C, x C

end

theorem weighted_cover_le : WeightedBound := by
  sorry

end Tuza
