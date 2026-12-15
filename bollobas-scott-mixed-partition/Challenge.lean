module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

/-! Independent statements. This file imports only Mathlib. See Solution for proofs. -/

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

namespace BollobasScott

/-- The mixed-size bipartition bound in Bollobás–Scott (2002), display (19), is false. -/
theorem not_bollobas_scott : ¬ Conjecture := by
  sorry

/-- Every cut misses the proposed bound by more than m/10000 on one side.
The simple hypergraph has both 3-edges and 6-edges. -/
theorem arbitrarily_large_counterexamples (M : ℕ) :
    ∃ (V : Type) (_fin : Fintype V) (_eq : DecidableEq V) (H : Hypergraph V),
      M ≤ H.card ∧ (∀ e ∈ H, e.card = 3 ∨ e.card = 6) ∧
      0 < edgeCount H 3 ∧ 0 < edgeCount H 6 ∧
      ∀ A : Finset V, min (meeting H A : ℝ) (meeting H Aᶜ : ℝ) <
        7 * (edgeCount H 3 : ℝ) / 8 + 63 * (edgeCount H 6 : ℝ) / 64 -
          (H.card : ℝ) / 10000 := by
  sorry

/-- Every interval containing the two obstruction sizes fails for each fixed k ≥ 2. -/
theorem negative {k s r : ℕ} (hk : 2 ≤ k) (_hs : 1 ≤ s) (_hsr : s ≤ r)
    (hr : 2 * max s 3 ≤ r) : ¬ Good k s r := by
  sorry

/-- For simple hypergraphs the bound holds through rank three without degree assumptions. -/
theorem positive {k s r : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (_hsr : s ≤ r)
    (hr : r ≤ 3) : Good k s r := by
  sorry

/-- Sharp threshold under vanishing relative pair codegree. -/
theorem Companion.sharp_threshold {k s r : ℕ} (hk : 2 ≤ k) (hs : 3 ≤ s) (hsr : s ≤ r) :
    Companion.Good k s r ↔ r < 2*s := by
  sorry

/-- Sharp threshold under the short-extension hypothesis. -/
theorem core_threshold {k s r h : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (hsr : s ≤ r)
    (hh : 2 ≤ h) (ha : s ≤ h+1) : CoreGood k s r h ↔ r < 2*(h+1) := by
  sorry

/-- Sharp threshold under the vertex-density hypothesis. -/
theorem dense_threshold {k s r a : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (hsr : s ≤ r)
    (ha : 1 ≤ a) (hsa : s ≤ a+2) : DenseGood k s r a ↔ r < 2*(a+2) := by
  sorry

/-- Two colors and rank at most four. Only vertices other than v need a degree bound. -/
theorem Hub.one_heavy_four {V : Type} [DecidableEq V] [Fintype V] (H : Hypergraph V) (v : V)
    (hr : ∀ e ∈ H, 1 ≤ e.card ∧ e.card ≤ 4)
    {D E : ℝ} (hd : 0 ≤ D) (hdeg : ∀ w, w ≠ v → (Reserve.degree H w : ℝ) ≤ D)
    (he : 0 ≤ E) (hs : 16*H.card*(D+1) ≤ E^2) : Feasible 2 H (E+1) := by
  sorry

theorem positive_four : Good 2 1 4 := by
  sorry

theorem published_four : AsymptoticBound 4 := by
  sorry

end BollobasScott
