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
namespace Loom
open Finset
variable {V : Type} [DecidableEq V] {r m : ℕ}
theorem reduction (hr : 1 ≤ r) (hm : 2 ≤ m) (H : Fin m → Set (Finset V))
    (size : ∀ i, ∀ e ∈ H i, e.card = r)
    (cross : ∀ i j, i ≠ j → ∀ e ∈ H i, ∀ f ∈ H j, (e ∩ f).Nonempty)
    (large : ∀ i (s : Finset V), s.card < r → ∃ e ∈ H i, Disjoint e s) :
    ∃ P : Finset V, P.card ≤ 2*r^(r+1) ∧ ∀ i, ∀ e ∈ H i, e ⊆ P := by sorry
theorem duality [Fintype V] (H : Family V) (hne : ∀ e ∈ H, e.Nonempty) (b : ℝ) :
    Lower H b ↔ Match H b := by sorry
theorem bound [Fintype V] (hr : 2 ≤ r) (hm : r+2 ≤ m)
    (H : Fin m → Family V) (hs : System r H) :
    ∃ i, ∃ y : V → ℝ, (∀ v, 0 ≤ y v) ∧ (∀ e ∈ H i, 1 ≤ ∑ v ∈ e, y v) ∧
      ∑ v, y v ≤ threshold r := by sorry
theorem classification [Fintype V] (hr : 2 ≤ r) (hm : r+2 ≤ m)
    (H : Fin m → Family V) (hs : System r H) (h : ∀ i, Lower (H i) (threshold r)) :
    ∃ L, Plane r L ∧ ∀ i, H i = L := by sorry
theorem conjecture34 (hr : 2 ≤ r) (hm : r+2 ≤ m) :
    sSup (values r m) ≤ threshold r ∧ (sSup (values r m) = threshold r ↔ HasPlane r) := by sorry
theorem attainment (hr : 2 ≤ r) (hm : 2 ≤ m) (h : (r : ℝ)-1 < sSup (values r m)) :
    IsGreatest (values r m) (sSup (values r m)) := by sorry
theorem rank_one (hm : 2 ≤ m) : IsGreatest (values 1 m) 1 := by sorry
theorem question32 (hr : 2 ≤ r) :
    Sharp r ↔ ∃ n, ∃ H : Fin (r+1) → Family (Fin n), Affine r H := by sorry
theorem order_six : ¬ Sharp 6 := by sorry
end Loom
