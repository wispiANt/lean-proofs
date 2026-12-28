module

public import Chord.IIDKernelAssembly
public import Chord.PoissonKernelAssembly
public import Chord.ChordExactKernel

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Chord

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/- Elaborate the integral with the normed-space instance of the standalone challenge. -/
attribute [-instance] InnerProductSpace.toNormedSpace in
theorem iid_bound {d : ℕ} (hd : 1 ≤ d) {c l μ : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (Y : Fin d → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hlaw : ∀ i j, P.map (Y i) = P.map (Y j))
    (hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ) :
    let b := d * μ / c - l
    let p := P.real {ω | ∑ i, Y i ω ≤ b}
    p ≤ V d c l ∧ (0 < V d c l → p = V d c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0, 1} : Set ℝ)) ∧
      ∃ k : ℕ, b = k ∧ c * (k + l) ≤ d ∧ candidate d c l k = V d c l) := by
  exact iid_bound_of_chordKernelCondition AnalyticKernel.chordKernelCondition
    P hd hc hl Y hmeas hind hlaw hrange hmean

attribute [-instance] InnerProductSpace.toNormedSpace in
theorem poisson_bound {c l : ℝ} (hc : 1 < c) (hl : 0 < l)
    (ν : Measure ℝ) (hsupp : ∀ᵐ w ∂ν, w ∈ Set.Ioc (0 : ℝ) 1)
    (hfin : Integrable (fun w => w) ν)
    (S : Ω → ℝ) (hlaw : PoissonSum P c ν S)
    (hb : 0 ≤ (∫ w, w ∂ν) - l) :
    let b := (∫ w, w ∂ν) - l
    let p := P.real {ω | S ω ≤ b}
    p ≤ Vinf c l ∧ (p = Vinf c l → ∀ᵐ w ∂ν, w = 1) := by
  exact poisson_bound_of_chordKernelCondition AnalyticKernel.chordKernelCondition
    P hc hl ν hsupp hfin S hlaw hb

end Chord
