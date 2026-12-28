module

public import Joined.PairCutoffLaws
public import Joined.Tree.CurvaturePrimitive
public import Joined.Tree.GaussianCurvatureTest

@[expose] public section

open Finset Filter Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- The short-cutoff reservoir arranged at the scale of Proposition 24.6. -/
noncomputable def curvatureCubicBudget (D : PairCutoffSequence) (i : ℕ) : ℝ :=
  (∑ x, |D.coeff i x|^3)/((D.s.params i).r*(D.K i : ℝ))

/-- The target curvature identity on the actual finite-cutoff
sequences in setting (T). -/
def Stmt_24_6 (c₁ : ℝ) : Prop :=
  ∀ (D : PairCutoffSequence) (B : ℕ → ℝ), D.Valid c₁ → D.Projected →
    (∀ᶠ i in atTop, 1+|D.mean i|+D.gain i ≤ B i) →
    LittleO (curvatureCubicBudget D) B →
    LittleO (fun i => (D.M i : ℝ)^2/D.K i) B →
    BigO B (fun i => (D.M i : ℝ)) →
    (LittleO (fun i => let b := Split.pure (D.s.params i) (D.K i); b.α+b.β)
      (fun i => 1/(Split.pure (D.s.params i) (D.K i)).P)) →
    let b i := Split.pure (D.s.params i) (D.K i)
    LittleO (fun i => (b i).P*(D.tests i).average
      (fun o u => originPrimitive (curvaturePhi (b i).cStar) ((D.tests i).cutoff o u / (b i).P))-D.mean i) B

end WindowTree
