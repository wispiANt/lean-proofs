module

public import Chord.KBoxSound2

@[expose] public section

/-! The curvature tests at the two ends of the δ range. -/

namespace Chord.AnalyticKernel.MeanBox

/-- `last` is the end δ = 28/25. The cap comes from n₀+n₁m. -/
def ktab (n₀ n₁ : Nat) (last : Bool) : KTest :=
  match last with
  | false => ⟨699051,349525,1747626,2097153,1492473,n₀,n₁⟩
  | true => ⟨1174405,0,2222981,2222982,1142947,n₀,n₁⟩

end Chord.AnalyticKernel.MeanBox
