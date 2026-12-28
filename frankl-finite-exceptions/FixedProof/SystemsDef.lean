module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The nonlinear systems in Proposition 63

The systems are from compose57 §6, steps 18 and 19 and cube50 §18, Proposition 63.
They serve the one-family theorem for Frankl's conjecture, as stated in Yulai Ma,
*The Erdős-Frankl conjecture on multiple intersections in the Boolean cube*,
arXiv:2612.29659v1, p. 2. The related cross-family question is Problem 12.10
of P. Frankl and N. Tokushige, *Extremal Problems for Finite Sets*, AMS 2018.
The range 2k ≤ n + t + r − 3 is covered by Ma's Theorem 1.2 and independently
by Kupavskii and Shubin, arXiv:2612.36093.
-/

open Finset MeasureTheory

namespace Nonlinear
noncomputable section

def slope (C₀ x : ℝ) : ℝ := C₀ * Real.sqrt (1 + x ^ 2)

/-- Smooth saturation of the identity, with derivative supported on [-2, 2]. -/
def saturation (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, Real.smoothTransition ((4 - u ^ 2) / 3)

def penalty (C₀ x t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, Real.exp (slope C₀ x * saturation u) - 1

def radiusMask (δ x : ℝ) : ℝ := Real.smoothTransition ((x ^ 2 - δ ^ 2) / (3 * δ ^ 2))

/-- A smooth, positive denominator agreeing with the squared score wherever
the radius cutoff is positive. -/
def ratioDenom (δ x : ℝ) : ℝ :=
  x ^ 2 + δ ^ 2 * Real.smoothTransition (1 - x ^ 2 / δ ^ 2)

def ratioMask (δ α' α x y : ℝ) : ℝ :=
  Real.smoothTransition ((α ^ 2 - y ^ 2 / ratioDenom δ x) / (α ^ 2 - α' ^ 2))

def mask {r : ℕ} (δ α' α : ℝ) (i : Fin r) (x : Fin r → ℝ) : ℝ :=
  radiusMask δ (x i) * ∏ j ∈ univ.erase i, ratioMask δ α' α (x i) (x j)

def rowWeight {r : ℕ} (δ α' α : ℝ) (W : (Fin r → ℝ) → ℝ)
    (i : Fin r) (x : Fin r → ℝ) : ℝ :=
  W x * mask δ α' α i x

def remainderWeight {r : ℕ} (δ α' α : ℝ) (W : (Fin r → ℝ) → ℝ)
    (x : Fin r → ℝ) : ℝ :=
  W x - ∑ i, rowWeight δ α' α W i x

def nonlinearSystem {r : ℕ} (C₀ δ α' α : ℝ) (W : (Fin r → ℝ) → ℝ)
    (i j : Fin r) (z : ℝ) (x : Fin r → ℝ) : ℝ :=
  rowWeight δ α' α W i x *
    if j = i then z + penalty C₀ (x i) (z - x j)
    else z - penalty C₀ (x i) (-((r : ℝ) - 1) * (z - x j)) / ((r : ℝ) - 1)

def linearSystem {r : ℕ} (δ α' α : ℝ) (W : (Fin r → ℝ) → ℝ)
    (z : ℝ) (x : Fin r → ℝ) : ℝ :=
  remainderWeight δ α' α W x * z

end
end Nonlinear
