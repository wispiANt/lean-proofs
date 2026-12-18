module
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section

noncomputable section
namespace Krivine

def f (x y : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k =>
    if k % 2 = 1 then
      (∏ j ∈ Finset.range (k / 2), (x + 2 * (j : ℝ)) * (y + 2 * (j : ℝ))) /
        (Nat.factorial k : ℝ)
    else 0

def Inverts (x y : ℝ) (c : PowerSeries ℝ) : Prop :=
  PowerSeries.constantCoeff c = 0 ∧
  PowerSeries.subst c (f x y) = PowerSeries.X ∧
  PowerSeries.subst (f x y) c = PowerSeries.X

def Level (c : PowerSeries ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ HasSum (fun n : ℕ => |PowerSeries.coeff (n+1) c| * r^(n+1)) 1

theorem minimum (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    let x := 1 - a
    let y := 1 - b
    (∃! c, Inverts x y c) ∧
    ∀ c, Inverts x y c →
      PowerSeries.coeff 1 c = 1 ∧ PowerSeries.coeff 3 c = -(x*y)/6 ∧
      (x*y = 0 → c = PowerSeries.X) ∧
      (x*y = 1 → ∀ i : ℕ, PowerSeries.coeff (2*i) c = 0 ∧
        PowerSeries.coeff (2*i+1) c = (-1 : ℝ)^i / (Nat.factorial (2*i+1) : ℝ)) ∧
      (∃! r, Level c r) ∧
      ∀ r, Level c r → Real.arsinh 1 ≤ r ∧ (r = Real.arsinh 1 ↔ a = 0 ∧ b = 0) := by
  sorry

end Krivine
