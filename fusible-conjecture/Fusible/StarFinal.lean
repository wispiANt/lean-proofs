module

public import Fusible.Final
public import Fusible.Star

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.Unconditional
open FusibleNumber.TheoremC.HeightBridge
noncomputable section

/-- The strict-star premise, proved: StrictStarLowRows from the mixed rows (Star.lean). -/
theorem strictStarLowRows_proved : StrictStarLowRows :=
  StrictStarLowRows_of_mixed strictStarMixedRows_proved

/-- **Conjecture 7.1 below 3, no premise** (distinct from the conditional `HeightBridge.conj_below_3`, Below3.lean) (catalog form, = `TheoremC.conjecture_7_1` for q < 3):
for consecutive fusibles x < y and every fusible q < 3 in window n, the partner is fusible. -/
theorem conj_below_3 {x y q : ℚ} {n : ℕ} (hx : IsFusible x) (hy : IsFusible y) (xy : x < y)
    (gap : ∀ z, IsFusible z → z ∉ Set.Ioo x y) (hq : IsFusible q) (hlt : q < 3)
    (iv : q ∈ Set.Ico (edge x y n) (edge x y (n+1))) :
    IsFusible (2*q - 1 - x - (2 - 1/2^n)*(y-x)) :=
  conj_below_3_catalog_lemma3 strictStarLowRows_proved hx hy xy gap hq hlt iv

/-- The same with the height equality h(q) = h(partner) + 1. -/
theorem conj_below_3_height {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) (hlt : q < 3) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  conj_below_3_final strictStarLowRows_proved MixedDigitsRows_proved DoubleUpperRemaining_proved iv hq hlt

#print axioms strictStarMixedRows_proved
#print axioms strictStarLowRows_proved
#print axioms conj_below_3
#print axioms conj_below_3_height
end
end FusibleNumber.TheoremC.HeightBridge.Unconditional
