module
public import Mathlib.Tactic
@[expose] public section
namespace Loom
open Finset
variable {V : Type} [DecidableEq V] {m : ℕ}
abbrev Family (V : Type) := Finset (Finset V)
def active (H : Family V) := H.biUnion id
def System (r : ℕ) (H : Fin m → Family V) : Prop :=
  (∀ i, ∀ e ∈ H i, e.card = r) ∧
  ∀ i j, i ≠ j → ∀ e ∈ H i, ∀ f ∈ H j, (e ∩ f).Nonempty
noncomputable def load (H : Family V) (w : Finset V → ℝ) (v : V) :=
  ∑ e ∈ H, if v ∈ e then w e else 0
def Match (H : Family V) (b : ℝ) : Prop :=
  ∃ w : Finset V → ℝ, (∀ e ∈ H, 0 ≤ w e) ∧ (∀ v, load H w v ≤ 1) ∧
    b ≤ ∑ e ∈ H, w e
def Lower [Fintype V] (H : Family V) (b : ℝ) : Prop :=
  ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → (∀ e ∈ H, 1 ≤ ∑ v ∈ e, y v) → b ≤ ∑ v, y v
noncomputable def threshold (r : ℕ) : ℝ := (r : ℝ) - 1 + 1 / r
def values (r m : ℕ) : Set ℝ :=
  {b | ∃ n, ∃ H : Fin m → Family (Fin n), System r H ∧ ∀ i, Lower (H i) b}
def Plane (r : ℕ) (L : Family V) : Prop :=
  (active L).card = r*(r-1)+1 ∧ L.card = r*(r-1)+1 ∧
  (∀ e ∈ L, e.card = r) ∧
  (∀ e ∈ L, ∀ f ∈ L, e ≠ f → (e ∩ f).card = 1) ∧
  ∀ v ∈ active L, ∀ w ∈ active L, v ≠ w → ∃! e, e ∈ L ∧ v ∈ e ∧ w ∈ e
def HasPlane (r : ℕ) := ∃ n, ∃ L : Family (Fin n), Plane r L
def Affine (r : ℕ) (H : Fin (r+1) → Family V) : Prop :=
  System r H ∧ ∃ P : Finset V, P.card = r*r ∧
    (∀ i, (H i).card = r ∧ active (H i) = P ∧ (H i : Set (Finset V)).Pairwise Disjoint) ∧
    (∀ i j, i ≠ j → ∀ e ∈ H i, ∀ f ∈ H j, (e ∩ f).card = 1) ∧
    ∀ v ∈ P, ∀ w ∈ P, v ≠ w → ∃! e, (∃ i, e ∈ H i) ∧ v ∈ e ∧ w ∈ e
def Sharp (r : ℕ) := ∃ n, ∃ H : Fin (r+1) → Family (Fin n),
  System r H ∧ ∀ i, Match (H i) r
end Loom
