module

public import Fusible.Rows
public import Fusible.DblUpper

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge
noncomputable section

/-- 7.1 below 3 (catalog form): only the strict-star premise remains; the four mixed digit
    rows are proved in Rows.lean. -/
theorem conj_below_3_catalog_lemma3 (star : StrictStarLowRows)
    {x y q : ℚ} {n : ℕ} (hx : IsFusible x) (hy : IsFusible y) (xy : x < y)
    (gap : ∀ z, IsFusible z → z ∉ Set.Ioo x y) (hq : IsFusible q) (hlt : q < 3)
    (iv : q ∈ Set.Ico (edge x y n) (edge x y (n+1))) :
    IsFusible (2*q - 1 - x - (2 - 1/2^n)*(y-x)) :=
  conj_below_3_catalog_two star MixedDigitsRows_proved hx hy xy gap hq hlt iv

#print axioms MixedDigitsRows_proved
#print axioms conj_below_3_catalog_lemma3
end
end FusibleNumber.TheoremC.HeightBridge
