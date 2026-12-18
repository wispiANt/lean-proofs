module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Evans
open Finset

abbrev Plane := ℝ × ℝ
abbrev Path := ℝ → Plane

/-- The time parameter runs from positive infinity to negative infinity.
Properness is escape from every bounded box at both ends. -/
def SimpleProper (p : Path) : Prop :=
  Continuous p ∧ Function.Injective p ∧
  ∀ B : ℝ, ∃ T : ℝ, ∀ t : ℝ, T < |t| → B < |(p t).1| ∨ B < |(p t).2|

def height (q : Plane) (a : ℝ) := q.2 - a * q.1 + a ^ 2

/-- A unique crossing, with opposite strict sides on its two sides. -/
def Cross (p : Path) (a u : ℝ) : Prop :=
  height (p u) a = 0 ∧
  ((∀ t, u < t → 0 < height (p t) a) ∧ (∀ t, t < u → height (p t) a < 0) ∨
   (∀ t, u < t → height (p t) a < 0) ∧ (∀ t, t < u → 0 < height (p t) a))

def pow2 (j : ℕ) : ℝ := 2 ^ j
def red (n : ℕ) (a : ℝ) := ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ a = pow2 j
def blue (n : ℕ) (a : ℝ) := ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ a = pow2 (n+j)
def chord (u v a : ℝ) := a^2 - ((u+v)*a - u*v)

/-- The chord test measures the signed height of (a,a²) above the
line through (u,u²) and (v,v²). Strict signs persist on convex hulls. -/
def Geometry (n : ℕ) : Prop :=
  StrictMono pow2 ∧
  (∀ u v a : ℝ, u ≠ v → a ≠ u → a ≠ v → chord u v a ≠ 0) ∧
  (∃ d, (∀ a, red n a → a < d) ∧ (∀ b, blue n b → d < b)) ∧
  (∀ u v a, red n u → red n v → blue n a → 0 < chord u v a) ∧
  (∀ u v a, blue n u → blue n v → red n a → 0 < chord u v a)

variable {m : ℕ}

def below (q : Plane) (a : Fin m → ℝ) : Finset (Fin m) :=
  univ.filter fun i => 0 < height q (a i)

/-- Index i names the two events of pair i, in either internal order.
A cut is a sample in each even cell, including both end cells. -/
def Walk (n start m : ℕ) (p : Path) : Prop :=
  SimpleProper p ∧ m ≤ n ∧
  ∃ (r b u v : Fin m → ℝ) (cut : ℕ → ℝ),
    Function.Injective r ∧ Function.Injective b ∧
    (∀ i, red n (r i) ∧ blue n (b i) ∧ Cross p (r i) (u i) ∧ Cross p (b i) (v i) ∧
      u i ≠ v i ∧ cut (i.val+1) < u i ∧ u i < cut i.val ∧
      cut (i.val+1) < v i ∧ v i < cut i.val) ∧
    (let level := fun k => (below (p (cut k)) r).card + (below (p (cut k)) b).card
     level 0 = start ∧ ∀ k, k < m → level k ≤ level (k+1))

def Opt (n start : ℕ) (allowed : Path → Prop) (L : ℕ) : Prop :=
  (∃ m p, allowed p ∧ Walk n start m p ∧ L = 2*m) ∧
  ∀ m p, allowed p → Walk n start m p → 2*m ≤ L

def Gap (C n : ℕ) (allowed : Path → Prop) : Prop :=
  Opt n n allowed (2*n) ∧
  ∃ L, Opt n 2 allowed L ∧ 0 < L ∧ L ≤ 6 ∧ C*L < 2*n

theorem fixed (C n : ℕ) (hC : 1 ≤ C) (hn : 3*C < n) :
    Geometry n ∧ ∃ p, Walk n n n p ∧ Gap C n (fun q => q = p) := by
  sorry

theorem reoptimized (C n : ℕ) (hC : 1 ≤ C) (hn : 3*C < n) :
    Geometry n ∧ Gap C n (fun _ => True) := by
  sorry
end Evans
