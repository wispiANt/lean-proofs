module

public import Shen.Structure.Reduction
public import Shen.Structure.Separation.Partners
public import Shen.Structure.Parameters.Density

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset Staircase Separation
open scoped Classical

/-! Interface between the sampling modules and the circulation modules.
The three structures below are the only data passed between them.
Nothing in this file asserts that they exist. -/

/-- Cells are indexed by words. For positive word length, `Near` means equality or a change of one letter. -/
abbrev Word (s d : ℕ) := Fin s → Fin d

def Near {s d : ℕ} (U V : Word s d) : Prop := ∃ t, ∀ u, u ≠ t → U u = V u

variable {r c s d : ℕ}

/-- The members of the cell U. -/
def cellOf (cell : Fin r → Word s d) (U : Word s d) : Finset (Fin r) :=
  univ.filter fun i => cell i = U

/-- Members of U with sign z in column x. -/
def signed (A : Board r c) (cell : Fin r → Word s d) (U : Word s d) (x : Fin c) (z : ℤ) :
    Finset (Fin r) :=
  univ.filter fun i => cell i = U ∧ A i x = z

/-- Cells have size k or k+1 and pattern-count error at most k/d²⁵. -/
structure Cells (A : Board r c) (γ : ℝ) (k s d : ℕ) where
  cell : Fin r → Word s d
  lower : ∀ U, k ≤ (cellOf cell U).card
  upper : ∀ U, (cellOf cell U).card ≤ k+1
  pattern : ∀ U x y z u v w,
    |((univ.filter fun i => cell i = U ∧ A i x = u ∧ A i y = v ∧ A i z = w).card : ℝ) -
      (k:ℝ)/r * (univ.filter fun i => A i x = u ∧ A i y = v ∧ A i z = w).card| ≤ (k:ℝ)/(d:ℝ)^25
  one : ∀ U V x z i, IsSign z →
    fraction (signed A cell U x z) (ball A i (3 * eta γ)) +
      fraction (signed A cell V x (-z)) (ball A i (3 * eta γ)) ≤ 1 - γ^2/2
  two : ∀ U V x z i p, IsSign z →
    let S := ball A i (3 * eta γ) ∪ ball A p (2 * eta γ)
    fraction (signed A cell U x z) S + fraction (signed A cell V x (-z)) S ≤ 2 - γ^2

/-- Fractional matchings with exact marginals and zero aggregate skew. -/
structure Weights (A : Board r c) (cell : Fin r → Word s d) (D : ℕ) where
  w : Fin c → Fin r → Fin r → ℝ
  support : ∀ x i j, ¬(A i x = 1 ∧ A j x = -1 ∧ Near (cell i) (cell j)) → w x i j = 0
  close : ∀ x i j, A i x = 1 → A j x = -1 → Near (cell i) (cell j) →
    |w x i j - 2/(D:ℝ)| ≤ 2/(D:ℝ)/(d:ℝ)^10
  row : ∀ x i, A i x = 1 → ∑ j, w x i j = 1
  col : ∀ x j, A j x = -1 → ∑ i, w x i j = 1
  cancel : ∀ i j, ∑ x, w x i j = ∑ x, w x j i

/-- Matched positive rows of the ordered block U,V in column x. -/
def block {A : Board r c} (P : Matching A) (cell : Fin r → Word s d) (x : Fin c)
    (U V : Word s d) : Finset (Fin r) :=
  univ.filter fun p => A p x = 1 ∧ cell p = U ∧ cell (P.mate x p) = V

/-- Integral matching estimates for skew, separated partners and simultaneous passages. -/
structure Rounded {A : Board r c} (P : Matching A) (cell : Fin r → Word s d)
    (γ : ℝ) (D : ℕ) : Prop where
  support : ∀ x i, A i x = 1 → Near (cell i) (cell (P.mate x i))
  small : ∀ i j, |P.skew i j| * (D:ℤ)^30 ≤ c
  partners : ∃ n : ℕ, 1 ≤ n ∧ ∀ x U V, Near U V → 
    n ≤ (block P cell x U V).card ∧ (block P cell x U V).card ≤ 2*n ∧ ∀ i,
      delta γ/2 * n ≤ ((block P cell x U V).filter fun p => 3 * eta γ < rho A i p ∧
        3 * eta γ < rho A i (P.mate x p) ∧ eta γ ≤ rho A p (P.mate x p)).card ∧
      ((block P cell x U V).filter fun p => rho A i p ≤ 3 * eta γ).card +
        ((block P cell x U V).filter fun p => rho A i (P.mate x p) ≤ 3 * eta γ).card <
        (block P cell x U V).card
  available : ∀ i i' j j', i ≠ i' → j ≠ j' → Near (cell i) (cell j) → Near (cell i') (cell j') →
    c ≤ D^6 * (univ.filter fun x => A i x = 1 ∧ A i' x = 1 ∧ A j x = -1 ∧ A j' x = -1).card →
    c ≤ 64 * D^8 * (univ.filter fun x => A i x = 1 ∧ A i' x = 1 ∧
      P.mate x i = j ∧ P.mate x i' = j').card

/-- One threshold, before both dimensions and the board. -/
def Eventually (Q : ∀ {r c : ℕ}, Board r c → Prop) : Prop :=
  ∃ M : ℕ, ∀ {r c : ℕ}, 0 < r → 0 < c → Even r → Even c → M ≤ r →
    r ≤ c^10 → c < r^100 → ∀ A : Board r c, Balanced A → dense A ((radius r)^4) → Q A

abbrev CellsFor (A : Board r c) :=
  Cells A ((radius r)^4) (Parameters.size r) 96000 (Parameters.alphabet r)

/-- Existence of a suitable partition, proved in Sampling.Cells. -/
def CellsExist : Prop := Eventually fun A => Nonempty (CellsFor A)

/-- Existence of fractional weights, proved in Circulation.WeightsExist. -/
def WeightsExist : Prop := Eventually fun {r _} A =>
  ∀ C : CellsFor A, Nonempty (Weights A C.cell (Parameters.scale r))

/-- Existence of an integral rounding, proved in Sampling.Rounding. -/
def RoundingExists : Prop := Eventually fun {r _} A =>
  ∀ C : CellsFor A, Weights A C.cell (Parameters.scale r) →
    ∃ P : Matching A, Rounded P C.cell ((radius r)^4) (Parameters.scale r)

/-- Correction to a tiling, proved in Correction.CorrectionExists. -/
def CorrectionExists : Prop := Eventually fun {r _} A =>
  ∀ (C : CellsFor A) (P : Matching A),
    Rounded P C.cell ((radius r)^4) (Parameters.scale r) → Tiles A

end BrualdiShen.Crossing
