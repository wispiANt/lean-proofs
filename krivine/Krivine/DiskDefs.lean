module
public import Krivine.Revert
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace Krivine.Disk

def D (t : ℝ) (w : ℂ) : ℂ :=
  Complex.cos w / Complex.sqrt (1 - (t:ℂ) * Complex.sin w ^ 2)

def Lower (t : ℝ) (w : ℂ) : Prop :=
  Real.cos ‖w‖ * (1 + t * Real.sin ‖w‖ ^ 2 / 2) ≤ (D t w).re

def Difference (t : ℝ) (w : ℂ) : Prop :=
  ‖D t w - 1‖ ≤ (1-t) * ‖Complex.sin w‖ ^ 2 / Real.cos ‖w‖ ^ 2

end Krivine.Disk
