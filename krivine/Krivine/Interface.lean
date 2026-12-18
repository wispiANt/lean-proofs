module
public import Krivine.Low
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open PowerSeries
namespace Krivine
noncomputable section

/-- The inputs are formal series. S and C can be any primitive and derivative. -/
def Formula (S C φ ψ : PowerSeries ℂ) : Prop :=
  ∀ n : ℕ, ((n : ℂ) + 1) * coeff (n + 1) (subst ψ S) =
    coeff n (C * φ ^ (n + 1))

def Bridge : Prop :=
  ∀ S C g φ ψ : PowerSeries ℂ, derivative S = C →
    constantCoeff ψ = 0 → coeff 0 φ ≠ 0 → g * φ = X →
    subst ψ g = X → subst g ψ = X → Formula S C φ ψ

end
end Krivine
