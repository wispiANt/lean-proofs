module

public import FixedProof.Close.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace LastClose

/-- **Proposition 13 (coupling)**, stated on the canonical product space
`Finset (Fin n) × ℝⁿ`. For `p = d/n ∈ [p₀, 1 - p₀]`, there is a joint law `μ`
whose first marginal is uniform on `d`-subsets of `Fin n`, whose second marginal
is `stdGaussian (Eucl n)`, and such that for every `x ≥ 1`, outside probability
`C exp(-x)`, all prefix counts satisfy
`|X_j - p j - σ ⟨V_j, G⟩| ≤ C (x + log(2 + min j (n - j)))`. -/
def Coupling (p₀ C : ℝ) : Prop :=
  0 < p₀ ∧ p₀ < 1 / 2 ∧ 0 < C ∧
  ∀ (n d : ℕ), 0 < n → d ≤ n → p₀ ≤ (d : ℝ) / n → (d : ℝ) / n ≤ 1 - p₀ →
    ∃ μ : Measure (Finset (Fin n) × Eucl n),
      IsProbabilityMeasure μ ∧
      (∀ S : Finset (Fin n), μ.real {ω | ω.1 = S} =
        if S.card = d then (n.choose d : ℝ)⁻¹ else 0) ∧
      (∀ B : Set (Eucl n), MeasurableSet B →
        μ.real {ω | ω.2 ∈ B} = (stdGaussian (Eucl n)).real B) ∧
      ∀ x : ℝ, 1 ≤ x →
        μ.real {ω | ∃ j : ℕ, j ≤ n ∧
          C * (x + Real.log (2 + min (j : ℝ) ((n : ℝ) - j))) <
            |((ω.1 ∩ Last.inside n j).card : ℝ) - (d : ℝ) / n * j -
              √((d : ℝ) / n * (1 - (d : ℝ) / n)) * ⟪prefVec n j, ω.2⟫|} ≤
          C * Real.exp (-x)

end LastClose
