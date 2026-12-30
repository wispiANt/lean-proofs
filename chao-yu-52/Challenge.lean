module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Archimedean

@[expose] public section
noncomputable section
open Finset
namespace GoodSets

variable {α : Type} [Fintype α] [DecidableEq α]

def Uniform (k : ℕ) (H : Finset (Finset α)) : Prop :=
  ∀ U ∈ H, U.card = k

def Marks (H : Finset (Finset α)) (S e : Finset α) : Prop :=
  e ⊆ S ∧ ∀ x ∈ e, S.erase x ∈ H

def good (k : ℕ) (E H : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact (univ.powersetCard (k+1)).filter fun S => ∃ e ∈ E, Marks H S e

def deg (H : Finset (Finset α)) (x : α) : ℕ :=
  (H.filter fun U => x ∈ U).card

def ratio (E H : Finset (Finset α)) : ℝ :=
  ((good 3 E H).card : ℝ)^2 / (E.card * (H.card : ℝ)^2)

theorem capacity {k : ℕ} (hk : 2 ≤ k) (E H : Finset (Finset α))
    (he : Uniform 2 E) (hh : Uniform k H) :
    2 * (good k E H).card^2 ≤ E.card * (k * H.card^2 - ∑ x, deg H x ^ 2) := by sorry

theorem finite_bound {k : ℕ} (hk : 2 ≤ k) (E H : Finset (Finset α))
    (he : Uniform 2 E) (hh : Uniform k H) (hn : k ≤ Fintype.card α) :
    2 * Fintype.card α * (good k E H).card^2 ≤
      k * (Fintype.card α - k) * E.card * H.card^2 := by sorry

theorem strict_bound (E H : Finset (Finset α)) (he : Uniform 2 E) (hh : Uniform 3 H)
    (hm : 0 < E.card) (hp : 0 < H.card) :
    ratio E H ≤ (3/2) * (1 - 3 / (Fintype.card α : ℝ)) ∧ ratio E H < 3/2 := by sorry

theorem extremizers (k q : ℕ) (hk : 2 ≤ k) (hq : 2 ≤ q) :
    ∃ E H : Finset (Finset (Fin k × Fin q)), Uniform 2 E ∧ Uniform k H ∧
      0 < E.card ∧ 0 < H.card ∧
      2 * (k*q) * (good k E H).card^2 = k * (k*q - k) * E.card * H.card^2 := by sorry

theorem sharp (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, ∃ E H : Finset (Finset (Fin 3 × Fin q)), Uniform 2 E ∧ Uniform 3 H ∧
      0 < E.card ∧ 0 < H.card ∧ 3/2 - ε < ratio E H := by sorry

end GoodSets
