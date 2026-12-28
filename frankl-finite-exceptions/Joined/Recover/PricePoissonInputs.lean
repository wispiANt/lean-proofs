module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Joined.ExponentEnvelope
public import Joined.PriceGaussian
public import Joined.Recover.BridgeInputs

@[expose] public section

/-! Interfaces for the diffuse recovery estimates. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Interval

noncomputable section

namespace Diffuse

def PriceTheorem : Prop :=
    ∀ (H A η : ℝ) (q : ℕ), 2 ≤ H → 1 ≤ A → 0 < η → η ≤ 1 →
      ∃ R : ℕ, ∀ (r N : ℕ), R ≤ r → 1 ≤ N →
        ∀ (T : Type) [Fintype T] (π₀ : PMF T) (a : T → Fin q → ℝ)
          (E : T → Set (Vec N)), (∀ τ j, |a τ j| ≤ A) →
          (∀ τ, MeasurableSet (E τ)) →
          (∃ (τ : Fin r → T) (g : Fin r → Vec N), (∀ i, g i ∈ E (τ i)) ∧
            ∑ i, g i = 0 ∧ ∀ j, (r : ℝ) * η < ∑ i, a (τ i) j) ∨
          (if q = 0 then
            ∃ v : Vec N, ‖v‖ = 1 ∧
              priceMass π₀ (fun τ => E τ ∩ {g | 0 ≤ inner ℝ v g}) ≤ 1 / H
          else
            ∃ (π : Fin q → ℝ) (v : Vec N), probabilityVector π ∧
              priceMass π₀ (fun τ => E τ ∩
                {g | 2 * η ≤ (∑ j, π j * a τ j) + inner ℝ v g}) ≤ 1 / H)

def PoissonMaximum : Prop :=
  ∀ (κ μ : Measure ℝ) [IsFiniteMeasure κ] [IsProbabilityMeasure μ]
    (hsupp : κ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (hlaw : IsJumpLaw κ μ)
    (d : ℝ) (hd : 0 < d),
    let p := (μ (Set.Iic (-d))).toReal
    p ≤ max (Real.exp (-d)) (1 / 2) ∧
      (p = max (Real.exp (-d)) (1 / 2) →
        d ≤ Real.log 2 ∧ κ = ENNReal.ofReal d • Measure.dirac 1)

end Diffuse
