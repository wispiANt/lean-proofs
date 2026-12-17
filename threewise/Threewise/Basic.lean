module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public noncomputable section
namespace Threewise
open scoped BigOperators

abbrev Cube (n : ℕ) := Fin n → ZMod 2
abbrev Family (n : ℕ) := Finset (Cube n)

variable {n : ℕ}

def ind (X : Family n) (x : Cube n) : ℝ := if x ∈ X then 1 else 0
def dens (X : Family n) : ℝ := 𝔼 x, ind X x
def mu (X : Family n) (x : Cube n) : ℝ := ind X x / dens X
def conv (f g : Cube n → ℝ) (x : Cube n) : ℝ := 𝔼 y, f y * g (x + y)
def moment (p : ℕ) (f : Cube n → ℝ) : ℝ := 𝔼 x, f x ^ p
def Flat (p : ℕ) (X : Family n) : Prop :=
  moment p (fun x => conv (mu X) (mu X) x - 1) ≤ (1/1024 : ℝ)^p

def Up (X : Family n) : Prop :=
  ∀ x ∈ X, ∀ y : Cube n, (∀ i, x i = 1 → y i = 1) → y ∈ X
def fixBits (I : Finset (Fin n)) (s x : Cube n) : Cube n :=
  fun i => if i ∈ I then s i else x i
def sect (X : Family n) (I : Finset (Fin n)) (s : Cube n) : Family n :=
  Finset.univ.filter fun x => fixBits I s x ∈ X
def err (f : Cube n → ℝ) (I : Finset (Fin n)) (s : Cube n) : ℝ :=
  𝔼 x, |f (fixBits I s x) - f x|
def bias (X : Family n) (i : Fin n) : ℝ :=
  𝔼 x, mu X x * (if x i = 1 then (1 : ℝ) else -1)

end Threewise
