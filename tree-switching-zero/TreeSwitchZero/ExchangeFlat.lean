module

public import TreeSwitchZero.FormsPaired
public import TreeSwitchZero.FormsSpecialize

@[expose] public section


/-! The cleared single-step identity of Wu and Yang, Lemma 3.2.
Here the weight vector is translated by a real constant k. -/
namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Primitive Primitive.Poly
noncomputable section

def ExchangeStep {ι J V : Type} [DecidableEq V] [Fintype J] [Fintype ι]
    (e : J → V) (A : ι → Pol V) (q : Pol V) (M : Submodule ℝ (RatFun V)) : Prop :=
  ∀ (h b : ι) (k : ι → ℝ) (t : RatFun V), t ∈ M →
  ∃ ps : List (MvPolynomial ι ℝ),
    (∀ p ∈ ps, ∃ S : Finset ι, h ∈ S ∧ b ∉ S ∧ p = ∑ a ∈ S, (X a + C (k a))) ∧
    ∃ y : MvPolynomial ι (RatFun V), (∀ d, y.coeff d ∈ M) ∧
    ∃ x : Poly ι (Vec J V),
      rep ((upper e univ (twist A q)).D x) +
        (∑ a, C (scalar (k a)) * rep (lift (dot (twist A q a ∘ e)) x)) =
      extend ps.prod * C (inc (A b) / inc q * t) - C (inc (A h) / inc q) * y

end
end TreeSwitchZero.Residue.Forms
