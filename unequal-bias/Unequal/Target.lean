module

public import Many.Defs
public import Mathlib.Algebra.Order.Antidiag.Pi

@[expose] public section

/-! Definitions of the target statement, identical to Challenge.lean.
The primitives `EF.Cross`, `EF.omissions`, `EF.μ` and `EF.W` are the definitions of the common-bias package. -/

open Finset
namespace Unequal
open EF
noncomputable section
variable {n r : ℕ}

/-- A block size `m` in `[t,n]` with row caps of total `m-t`. Caps need not be balanced. -/
def data (r n t : ℕ) : Finset (ℕ × (Fin r → ℕ)) :=
  (Icc t n).biUnion fun m => (piAntidiag univ (m-t)).image fun a => (m,a)

/-- Product of the row measures of the model with block size `d.1` and caps `d.2`. -/
def value (p : Fin r → ℝ) (d : ℕ × (Fin r → ℕ)) : ℝ := ∏ i, W (p i) d.1 (d.2 i)

/-- Row `i` consists of all sets omitting at most `d.2 i` points of one common `d.1`-set. -/
def Model (d : ℕ × (Fin r → ℕ)) (F : Fin r → Family n) : Prop :=
  ∃ C : PointSet n, C.card = d.1 ∧ ∀ i, F i = omissions C (d.2 i)

/-- Exact maximum, attained, with every equality case. -/
def Result (p : Fin r → ℝ) (n t : ℕ) : Prop :=
  ∃ M : ℝ, (∀ d ∈ data r n t, value p d ≤ M) ∧ (∃ d ∈ data r n t, value p d = M) ∧
    (∃ F : Fin r → Family n, Cross t F ∧ ∏ i, μ (p i) (F i) = M) ∧
    ∀ F : Fin r → Family n, Cross t F → ∏ i, μ (p i) (F i) ≤ M ∧
      (∏ i, μ (p i) (F i) = M ↔ ∃ d ∈ data r n t, value p d = M ∧ Model d F)


end
end Unequal
