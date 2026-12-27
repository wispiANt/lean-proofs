module

public import Balance

@[expose] public section

open Finset
noncomputable section
namespace TwoColours

/-- Unnormalised loads, with the common factor 2^r omitted. -/
def traceLoad {V : Type} (r : ℕ) (T : Family V) (w : Finset V → ℝ)
    (x : V → ℝ) (p : ℝ) :=
  ∑ S ∈ T, w S * ((∏ i ∈ S, x i) * p^(r-S.card))

end TwoColours
