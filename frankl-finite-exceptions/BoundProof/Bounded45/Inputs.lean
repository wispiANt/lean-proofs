module

public import Chord.Defs

@[expose] public section

/-! Two lower-tail inequalities supplied by Chord. -/

namespace Bounded45

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The proposition of `Chord.iid_bound` in Chord/ChordInequalities.lean. -/
def InequalityI.{u} : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (_hd : 1 ≤ d) {c l μ : ℝ} (_hc : 1 ≤ c) (_hl : 0 < l)
    (Y : Fin d → Ω → ℝ) (_hmeas : ∀ i, Measurable (Y i))
    (_hind : iIndepFun Y P) (_hlaw : ∀ i j, P.map (Y i) = P.map (Y j))
    (_hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    (_hmean : ∀ i, ∫ ω, Y i ω ∂P = μ),
    let b := d * μ / c - l
    let p := P.real {ω | ∑ i, Y i ω ≤ b}
    p ≤ Chord.V d c l ∧ (0 < Chord.V d c l → p = Chord.V d c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0, 1} : Set ℝ)) ∧
      ∃ k : ℕ, b = k ∧ c * (k + l) ≤ d ∧ Chord.candidate d c l k = Chord.V d c l)

/-- The proposition of `Chord.poisson_bound` in Chord/ChordInequalities.lean. -/
def InequalityIP.{u} : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {c l : ℝ} (_hc : 1 < c) (_hl : 0 < l)
    (ν : Measure ℝ) (_hsupp : ∀ᵐ w ∂ν, w ∈ Set.Ioc (0 : ℝ) 1)
    (_hfin : Integrable (fun w => w) ν)
    (S : Ω → ℝ) (_hlaw : Chord.PoissonSum P c ν S)
    (_hb : 0 ≤ (∫ w, w ∂ν) - l),
    let b := (∫ w, w ∂ν) - l
    let p := P.real {ω | S ω ≤ b}
    p ≤ Chord.Vinf c l ∧ (p = Chord.Vinf c l → ∀ᵐ w ∂ν, w = 1)

end Bounded45
