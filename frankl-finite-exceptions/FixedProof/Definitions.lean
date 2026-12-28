module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite estimates from cube50 §18 and compose57 §6 for Frankl’s conjecture
(Ma, arXiv:2612.29659, p. 2). See the enclosing package for credits. -/
namespace Curved
noncomputable section
open Real Finset intervalIntegral
noncomputable def score (x μ d : ℝ) := (x - μ) / d

def accept (b D z : ℝ) (f : Prop) : Prop := z ≤ D ∧ (z < -2*b*D ∨ f)

def weight (l x : ℝ) := exp (-l * x^2 / 2)
def primitive (l x : ℝ) := ∫ s in (0:ℝ)..x, weight l s
def penalty (A e : ℝ) := ∫ s in (0:ℝ)..e, (exp (A*s) - 1)
def lowerWeight (l y A : ℝ) := weight l y * (1 - exp (-A/2)/2)

def cost (l C b : ℝ) := l/2 * (4+3*b) * exp (l/2+C)
def moment (l C y e : ℝ) := e^2 * weight l y * exp (-C*|y|)
def charge (l δ y A e : ℝ) :=
  if 2*δ ≤ |y| then lowerWeight l y A * penalty A e else 0
def tail (l b δ y e : ℝ) :=
  if |e| ≤ 3*b*δ then 0 else l/2 * (2*|y|+|e|) * e^2

def slope (D x : ℝ) := D * √(1+x^2)


end
end Curved
