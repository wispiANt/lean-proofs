module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

/-! Definitions for mixed hypergraphs and their judicious partitions. -/

namespace BollobasScott
open Finset

/-- Finite simple hypergraphs. Repetitions of the same edge count only once. -/
abbrev Hypergraph (V : Type) := Finset (Finset V)

section
variable {V : Type} [DecidableEq V]

/-- Number of edges of size j. -/
def edgeCount (H : Hypergraph V) (j : ℕ) := (H.filter fun e => e.card = j).card

/-- Number of edges contained in A. -/
def internal (H : Hypergraph V) (A : Finset V) := (H.filter fun e => e ⊆ A).card

/-- Number of edges intersecting A. -/
def meeting (H : Hypergraph V) (A : Finset V) :=
  (H.filter fun e => (e ∩ A).Nonempty).card
end

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Smaller of the two incidence counts of a cut. -/
def score (H : Hypergraph V) (A : Finset V) : ℝ :=
  min (meeting H A : ℝ) (meeting H Aᶜ : ℝ)
end
end BollobasScott

namespace BollobasScott
open Finset Filter Asymptotics

/-- Sum of (1 - 2⁻ʲ) mⱼ over j = 1,...,r. -/
noncomputable def benchmark {V : Type} (r : ℕ) (H : Hypergraph V) : ℝ :=
  ∑ i ∈ range r, (1 - 1 / (2 : ℝ)^(i+1)) * (edgeCount H (i+1) : ℝ)

/-- Both classes of some cut must meet at least the benchmark plus the error.
A finite vertex type and a finset of nonempty edges model simple hypergraphs. -/
def Guarantee (r : ℕ) (err : ℕ → ℝ) : Prop :=
  ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Hypergraph V),
    M ≤ H.card → (∀ e ∈ H, 1 ≤ e.card ∧ e.card ≤ r) →
    ∃ A : Finset V, benchmark r H + err H.card ≤ score H A

/-- A single signed sublinear error works uniformly at this fixed rank. -/
def AsymptoticBound (r : ℕ) : Prop :=
  ∃ err : ℕ → ℝ, err =o[atTop] (fun m : ℕ => (m : ℝ)) ∧ Guarantee r err

/-- The two-class mixed-size proposal of Bollobás and Scott, display (19). -/
def Conjecture : Prop := ∀ r : ℕ, 2 ≤ r → AsymptoticBound r
end BollobasScott

namespace BollobasScott
open Finset Filter Asymptotics

/-- The uniform internal-edge target in each color. -/
noncomputable def target {V : Type} (k : ℕ) (H : Hypergraph V) : ℝ :=
  ∑ e ∈ H, (1 : ℝ) / (k : ℝ)^e.card

/-- A coloring with the indicated additive allowance in every class. -/
def Feasible {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (H : Hypergraph V)
    (loss : ℝ) : Prop :=
  ∃ c : V → Fin k, ∀ i, (internal H (univ.filter fun v => c v = i) : ℝ) ≤
    target k H + loss

/-- All simple hypergraphs on an interval of sizes, with no degree restriction. -/
def Good (k s r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (H : Hypergraph V), M ≤ H.card → (∀ e ∈ H, s ≤ e.card ∧ e.card ≤ r) →
    Feasible k H (ε * H.card)
end BollobasScott

namespace BollobasScott.Companion
open Finset

/-- For every allowed error fraction, a sufficiently small pair codegree
relative to the edge count guarantees a coloring meeting every internal
edge bound. The constants are uniform over all finite simple hypergraphs. -/
def Good (k s r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Hypergraph V),
      M ≤ H.card →
      (∀ e ∈ H, s ≤ e.card ∧ e.card ≤ r) →
      (∀ v w : V, v ≠ w →
        ((H.filter fun e => v ∈ e ∧ w ∈ e).card : ℝ) ≤ δ * H.card) →
      Feasible k H (ε * H.card)
end BollobasScott.Companion

namespace BollobasScott
open Finset

/-- Edges obtained by adding fewer than h vertices to a particular core. -/
def extensions {V : Type} [DecidableEq V] (H : Hypergraph V) (h : ℕ) (T : Finset V) :=
  H.filter fun e => T ⊆ e ∧ (e \ T).card < h

/-- Only short extensions of nonempty cores must have vanishing density.
The pair itself need not have small codegree in layers of size ≥ h+2. -/
def CoreGood (k s r h : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Hypergraph V),
      M ≤ H.card → (∀ e ∈ H, s ≤ e.card ∧ e.card ≤ r) →
      (∀ T : Finset V, T.Nonempty → ((extensions H h T).card : ℝ) ≤ δ * H.card) →
      Feasible k H (ε * H.card)

/-- The guarantee restricted to sequences with (n+1)^a = o(m). -/
def DenseGood (k s r a : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Hypergraph V),
      M ≤ H.card → (∀ e ∈ H, s ≤ e.card ∧ e.card ≤ r) →
      ((Fintype.card V : ℝ)+1)^a ≤ δ * H.card → Feasible k H (ε * H.card)

end BollobasScott

namespace BollobasScott.Reserve
open Finset
variable {V : Type} [DecidableEq V]

/-- Number of edges containing v. -/
def degree (H : Hypergraph V) (v : V) := (H.filter fun e => v ∈ e).card
end BollobasScott.Reserve
