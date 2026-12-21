module

public import TreeSwitchZero.FormsPaired
public import TreeSwitchZero.PeriodSpecialize

@[expose] public section


/-! The exchange construction still needed in §4. This is an identity
of polynomials in the parameters for a fixed, concrete arrangement.
The chart and the generic reference form are supplied by the reduction. -/
namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Primitive Primitive.Poly Substitution
noncomputable section

def ExchangeGoal : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (A : Paired I),
    (∀ i b, A i (i,b) ≠ 0) → ∀ (r : Col I) (b : Pol (Col I)),
    Generic (Lin (Col I) ℝ) univ (arrangement A) b →
    ∃ (q Δ : MvPolynomial (Label I) ℝ)
      (θ : MvPolynomial (Label I) (RatFun (Col I)))
      (x : Poly (Label I) (Vec (Directions r) (Col I))),
      q ≠ 0 ∧ constantCoeff Δ ≠ 0 ∧ InSpan A (constantCoeff θ) ∧
      rep ((upper (Subtype.val : Directions r → Col I) univ (twist (arrangement A) b)).D x) =
        extend q * (extend Δ - C (∏ j, ratio A j) * θ)

theorem period_of_exchange (h : ExchangeGoal) : Period := by
  intro I _ _ ne A ha
  let r : Col I := (Classical.choice ne, false)
  obtain ⟨b,hb,⟨g⟩⟩ := paired_exists A ha r
  obtain ⟨q,Δ,θ,x,hq,hΔ,hθ,he⟩ := h A ha r b hb
  exact period_at_zero A g q Δ θ x hq hΔ hθ he

theorem paired_of_exchange (h : ExchangeGoal) : PairedCoefficient :=
  paired_of_exact (exact_of_rational (rational_of_period (period_of_exchange h)))

end
end TreeSwitchZero.Residue.Forms
