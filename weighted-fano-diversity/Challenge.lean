module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic

@[expose] public section
open Finset
namespace Weighted

abbrev PointSet (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (PointSet n)

variable {n : ℕ}

/-- Intersection of each member of one family with each member of the other.
The assertion used below is Cross F F. -/
def Cross (A B : Family n) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ B, ¬Disjoint X Y

def deg (A : Family n) (x : Fin n) := #(A.filter fun X => x ∈ X)
def delta (H : Family n) := univ.sup (deg H)
noncomputable def score (C : ℝ) (H : Family n) := (#H : ℝ) - C * delta H

/-- Tail counts. A negative lower binomial index contributes zero. -/
def A (n k : ℕ) := (n-7).choose (k-3)
def D (n k : ℕ) := if 4 ≤ k then (n-7).choose (k-4) else 0
noncomputable def target (n k : ℕ) (C : ℝ) :=
  (7-3*C) * A n k + max 0 (28-16*C) * D n k

/-- Points on at least one line. -/
def supp (H : Family n) := H.biUnion id

structure TripleSystem (H : Family n) : Prop where
  size : ∀ T ∈ H, #T = 3
  meet : Cross H H
  miss : ∀ x y, ∃ T ∈ H, x ∉ T ∧ y ∉ T

/-- A Fano plane specified by incidence, allowing arbitrary labels.
One labeling has lines 012, 034, 056, 135, 146, 236, 245. -/
structure Plane (H : Family n) : Prop extends TripleSystem H where
  seven : #(supp H) = 7
  lines : #H = 7
  regular : ∀ i ∈ supp H, deg H i = 3
  pairs : ∀ i ∈ supp H, ∀ j ∈ supp H, i ≠ j → ∃! T, T ∈ H ∧ i ∈ T ∧ j ∈ T

/-- The 28 four-point traces containing a line. Equivalently these are
all four-point subsets of the core except complements of lines. -/
def quartets (H : Family n) : Family n :=
  (supp H).powersetCard 4 \ H.image (fun T => supp H \ T)

/-- All rank-k extensions with trace in a specified family. -/
def layer (k : ℕ) (S : PointSet n) (H : Family n) :=
  (univ.powersetCard k).filter fun X => X ∩ S ∈ H

def lineLayer (k : ℕ) (H : Family n) := layer k (supp H) H
def quads (k : ℕ) (H : Family n) := layer k (supp H) (quartets H)

def Balanced (S : PointSet n) (F : Family n) :=
  ∃ d, ∀ i ∈ S, deg F i = d

/-- Balance is required only on the core, even for nonempty tails. -/
def Selection (C : ℝ) (k : ℕ) (H G : Family n) :=
  G ⊆ quads k H ∧ (C < 7/4 → G = quads k H) ∧
  (7/4 < C → G = ∅) ∧ (C = 7/4 → Balanced (supp H) G)

def FanoForm (C : ℝ) (k : ℕ) (F : Family n) :=
  ∃ H G, Plane H ∧ Selection C k H G ∧ F = lineLayer k H ∪ G

/-- On six points choose one triple from each complementary pair, regularly.
An example is 012, 013, 024, 035, 045, 125, 134, 145, 234, 235. -/
def Six (H : Family n) : Prop :=
  ∃ S : PointSet n, #S = 6 ∧ supp H ⊆ S ∧ #H = 10 ∧
    (∀ i ∈ S, deg H i = 5) ∧ ∀ T ∈ S.powersetCard 3, T ∈ H ↔ S \ T ∉ H

/-- The Fano families and, at the lower endpoint in rank three, the
regular complementary orientations on six points. -/
def Extremal (C : ℝ) (k : ℕ) (F : Family n) :=
  FanoForm C k F ∨ k = 3 ∧ C = 3/2 ∧ Six F

variable {k : ℕ} {C : ℝ} {F : Family n}

theorem weighted_maximum (hk : 3 ≤ k) (lo : 3/2 ≤ C) (hi : C < 7/3)
    (hn : (10:ℝ)^18 * k ≤ (7-3*C)*n) :
    IsGreatest {d : ℝ | ∃ F : Family n, (∀ X ∈ F, #X = k) ∧ Cross F F ∧ score C F = d}
      (target n k C) := by
  sorry

theorem weighted_equality (hk : 3 ≤ k) (lo : 3/2 ≤ C) (hi : C < 7/3)
    (hn : (10:ℝ)^18 * k ≤ (7-3*C)*n)
    (size : ∀ X ∈ F, #X = k) (meet : Cross F F) :
    score C F ≤ target n k C ∧ (score C F = target n k C ↔ Extremal C k F) := by
  sorry
end Weighted
