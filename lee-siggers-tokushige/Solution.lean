module

public import LST

public section

namespace LST

/-- Lee, Siggers and Tokushige, Conjecture 1 in the full-binomial-tail convention, with equality and boundary cases. -/
theorem lee_siggers_tokushige : MainStatement := lee_siggers_tokushige_proof

/-- Frankl and Tokushige, Problem 12.11 for two equal biases, including all optimizers. -/
theorem fixed_dimension : FiniteStatement := fixed_dimension_proof

end LST
