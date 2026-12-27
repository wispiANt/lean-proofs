module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset

/-!
# Partition problems for finite hypergraphs

A colouring is a total function. Its fibres partition all vertices, including
isolates. We require surjectivity in the existence results and quantify over
even non-surjective colourings in the upper bounds.

An index is an edge *occurrence*. Two different indices may give the same
set. For simple examples we use the elements of a finset as the indices.
-/

@[expose] public section

noncomputable section
open Finset

namespace BollobasThomason

universe u v

variable {V : Type u} {I : Type v} {k : ℕ}

/-- The vertex class of colour `j`. -/
def part [Fintype V] (c : V → Fin k) (j : Fin k) : Finset V :=
  univ.filter fun x => c x = j

variable [DecidableEq V] [Fintype I]

/-- Total weight met by a set of vertices. Each edge contributes at most once. -/
def degree (E : I → Finset V) (w : I → ℝ) (A : Finset V) : ℝ :=
  ∑ i, if Disjoint (E i) A then 0 else w i

/-- Number of edge occurrences met by a class. -/
def count (E : I → Finset V) (A : Finset V) : ℕ :=
  (univ.filter fun i => ¬ Disjoint (E i) A).card

/-- The guaranteed fraction for an edge of size `h` and `k` classes. -/
def share (k h : ℕ) : ℝ := (h : ℝ) / ((h : ℝ) + k - 1)

def target (k : ℕ) (E : I → Finset V) (w : I → ℝ) : ℝ :=
  ∑ i, w i * share k (E i).card

/-- Zero-weight edges alone do not make a vertex active. -/
def active [Fintype V] (E : I → Finset V) (w : I → ℝ) : Finset V := by
  classical
  exact univ.filter fun x => ∃ i, 0 < w i ∧ x ∈ E i

/-- A lower bound is attained and no partition strictly improves it in every class. -/
def ExactOptimum [Fintype V] (k : ℕ) (E : I → Finset V) (w : I → ℝ) (t : ℝ) : Prop :=
  (∃ c : V → Fin k, Function.Surjective c ∧ ∀ j, t ≤ degree E w (part c j)) ∧
  (∀ c : V → Fin k, ∃ j, degree E w (part c j) ≤ t)

/-- The weighted lower bound for edges of size at least `k`. -/
def WeightedTheorem : Prop :=
  ∀ {V : Type u} {I : Type v} [Fintype V] [DecidableEq V] [Fintype I]
    (k : ℕ) (E : I → Finset V) (w : I → ℝ),
    2 ≤ k → (∀ i, k ≤ (E i).card) → (∀ i, 0 ≤ w i) → 0 < ∑ i, w i →
    ∃ c : V → Fin k, Function.Surjective c ∧ ∀ j, target k E w ≤ degree E w (part c j)

/-- Bollobás–Thomason, with the integer inequality obtained by clearing the
positive denominator. The number of edges is `Fintype.card I`. -/
def Conjecture : Prop :=
  ∀ {V : Type u} {I : Type v} [Fintype V] [DecidableEq V] [Fintype I]
    (r : ℕ) (E : I → Finset V),
    1 ≤ r → 1 ≤ Fintype.card I → (∀ i, (E i).card = r) →
    ∃ c : V → Fin r, Function.Surjective c ∧
      ∀ j, r * Fintype.card I ≤ (2 * r - 1) * count E (part c j)

/-- Equality in the weighted bound, under the same hypotheses. -/
def EqualityCases : Prop :=
  ∀ {V : Type u} {I : Type v} [Fintype V] [DecidableEq V] [Fintype I]
    (k : ℕ) (E : I → Finset V) (w : I → ℝ),
    2 ≤ k → (∀ i, k ≤ (E i).card) → (∀ i, 0 ≤ w i) → 0 < ∑ i, w i →
    (ExactOptimum k E w (target k E w) ↔
      (∀ i, 0 < w i → (E i).card = k) ∧
      (active E w).card = 2 * k - 1 ∧
      ∀ x ∈ active E w, ∀ y ∈ active E w, degree E w {x} = degree E w {y})

/-- Every `r`-set on `2r - 1` points, once each. -/
def complete (r : ℕ) : Finset (Finset (Fin (2 * r - 1))) :=
  univ.powersetCard r

def Sharpness : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    let K := complete r
    K.card = Nat.choose (2 * r - 1) r ∧ 0 < K.card ∧
    (∃ c : Fin (2 * r - 1) → Fin r, Function.Surjective c ∧
      ∀ j, r * K.card ≤ (2 * r - 1) * count (fun i : ↥K => i.val) (part c j)) ∧
    (∀ c : Fin (2 * r - 1) → Fin r,
      ∃ j, (2 * r - 1) * count (fun i : ↥K => i.val) (part c j) ≤ r * K.card)

/-- The centre is `none`, and the leaves are the `some` vertices. -/
def star (N : ℕ) : Finset (Finset (Option (Fin N))) :=
  (univ.powersetCard 3).filter fun e => none ∈ e

/-- A finite form of the triple-star estimate. -/
def StarEstimate : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    let S := star N
    S.card = Nat.choose N 2 ∧
    ∀ c : Option (Fin N) → Fin 4, ∃ j, c none ≠ j ∧
      (count (fun e : ↥S => e.val) (part c j) : ℝ) ≤
        (5 / 9 + 2 / (9 * ((N : ℝ) - 1))) * S.card

/-- The simultaneous asymptotic lower bound conjectured by Bollobás and Scott,
for simple triples and four classes, in epsilon form. Even empty classes are permitted here. -/
def SurveyBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Finset V)),
      M ≤ S.card → (∀ e ∈ S, e.card = 3) →
      ∃ c : V → Fin 4, ∀ j,
        (1 - (1 - 1 / 4 : ℝ) ^ 3 - ε) * S.card ≤
          (count (fun e : ↥S => e.val) (part c j) : ℝ)

/-- A fixed gap for arbitrarily many distinct triples. -/
def StarCounterexample : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, M < (star N).card ∧
    ∀ c : Option (Fin N) → Fin 4, ∃ j,
      (count (fun e : ↥(star N) => e.val) (part c j) : ℝ) ≤
        (1 - (1 - 1 / 4 : ℝ) ^ 3 - 1 / 64) * (star N).card) ∧
  ¬ SurveyBound

end BollobasThomason

namespace BollobasThomason

theorem bound : Conjecture := by sorry

theorem mixed : WeightedTheorem := by sorry

theorem optimality : Sharpness := by sorry

theorem characterization : EqualityCases := by sorry

theorem finiteStar : StarEstimate := by sorry

theorem counterexample : StarCounterexample := by sorry

theorem surveyFalse : ¬ SurveyBound := by sorry

end BollobasThomason
