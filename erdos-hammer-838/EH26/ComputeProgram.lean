module

public import EH26.ComputeSwap
import all Init.Data.Nat.Gcd
import all Init.Data.List.Sort.Basic

/-! The programs for the estimator and for the lower test.

For the requested definition f, extraction produces CodeOf.f and a
representation proof ProofOf.f. It can reuse existing proofs, inline
helpers or use proved equalities to replace definitions. The kernel
checks the generated declarations. The estimator encodes a rational
output as its integer numerator and natural denominator. -/

@[expose] public section
namespace EH26.ComputeProgram

/-- The estimator of Decoder72 with its answer written as a pair. -/
def output (k fuel : Nat) : Option (Int × Nat) :=
  (Frame.Decoder72.estimate k fuel).map fun q => (q.num,q.den)

end EH26.ComputeProgram

extract EH26.ComputeProgram.output
