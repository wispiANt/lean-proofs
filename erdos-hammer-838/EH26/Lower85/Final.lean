module

public import EH26.Lower85.Limit
public import EH26.Lower85.Theorem

/-! c ≥ 3/8 for the leading coefficient of Erdős–Hammer #838, without hypotheses.
The counting theorem is `Count.full`, the extraction input is `Connect.supplies`. -/

@[expose] public section
namespace Connect

open EH26.Sweep.Scalar.Field.Uni in
theorem coefficient_lower_three_eighths : R.rat (3/8) ≤ EH26.Joint.coefficient :=
  coefficient_three_eighths Count.full

open EH26.Sweep.Scalar.Field.Uni in
theorem bounds : R.rat (3/8) ≤ EH26.Joint.coefficient ∧ EH26.Joint.coefficient ≤ R.rat (1/2) :=
  ⟨coefficient_lower_three_eighths,EH26.Joint.bounds.2⟩

end Connect
