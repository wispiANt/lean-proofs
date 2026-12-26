module

public import LST.CoreEquality

@[expose] public section

namespace LST

/-- Lee–Siggers–Tokushige, with equality, all ties, and the half-bias endpoint for t = 1. -/
theorem lee_siggers_tokushige_proof : MainStatement :=
  reduce_core tail_estimate core_equality

end LST
