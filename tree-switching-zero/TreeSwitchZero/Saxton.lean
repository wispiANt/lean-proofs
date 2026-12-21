module

public import TreeSwitchZero.ExchangeFlatPaired
public import TreeSwitchZero.ParamResult
public import TreeSwitchZero.ReplaceBasis

@[expose] public section


/-! Wu and Yang's permanent theorem for arbitrary real matrices.
The two-copy reduction takes care of the sharp 2k−1 condition. -/
namespace TreeSwitchZero
open Residue Residue.Forms

theorem paired_exchange : ExchangeGoal := by
  intro I _ _ A ha r b hb
  exact exchange_result A ha r b hb (space A) (fun _ hz => space_span A hz)
    (first_space A ha) (inc (rows A)) (rows_ne A ha) (space_numerator A ha)
    (Flat.paired_step A ha r b hb)

theorem paired_coefficient : PairedCoefficient := paired_of_exchange paired_exchange

theorem permanent_minor : StrongMinor := strong_of_coefficient paired_coefficient

theorem saxton : PaperLib.Matrix.SaxtonPermanentConjecture :=
  saxton_of_two_k permanent_minor

end TreeSwitchZero
