module
public import Krivine.Atom

@[expose] public section

noncomputable section
namespace Krivine
open PowerSeries

def term (c : PowerSeries ℝ) (r : ℝ) (n : ℕ) :=
  |coeff (n+1) c| * r^(n+1)

def AtOne (c : PowerSeries ℝ) : Prop := Summable (term c 1)

def Saving (x y : ℝ) (c : PowerSeries ℝ) : Prop :=
  ∃ s : ℝ, HasSum (term c (Real.arsinh 1)) s ∧
    s ≤ 1 - 52/1000 * (1 - x*y)

def SineCoeffs (c : PowerSeries ℝ) : Prop :=
  ∀ i : ℕ, coeff (2*i) c = 0 ∧
      coeff (2*i+1) c = (-1 : ℝ)^i / (Nat.factorial (2*i+1) : ℝ)

def mixture {ι : Type} (s : Finset ι) (p t : ι → ℝ) : PowerSeries ℂ :=
  ∑ i ∈ s, (p i : ℂ) • Probe.F (t i)

def slope {ι : Type} (s : Finset ι) (p t : ι → ℝ) (w : ℂ) : ℂ :=
  ∑ i ∈ s, (p i : ℂ) * (Complex.cos w / Complex.sqrt (1 - (t i : ℂ) * Complex.sin w ^ 2))

end Krivine
