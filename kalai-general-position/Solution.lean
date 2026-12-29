module

public import GeneralPosition.Cascade
public import GeneralPosition.Finite
public import GeneralPosition.Tree

@[expose] public section

namespace Cascade

/-- Reay's dimension bound for finite sets in ordinary general position. -/
theorem reay_general_position : ReayGeneralPosition :=
  reay_of_no_failure fun _ _ _ => ⟨fun f => f.beyond_finite f.large⟩

/-- Kalai's cascade inequality, with one added to each dimension so that
the empty set contributes zero to the shifted sum. -/
theorem kalai_general_position : KalaiGeneralPosition :=
  reay_implies_kalai reay_general_position

end Cascade
