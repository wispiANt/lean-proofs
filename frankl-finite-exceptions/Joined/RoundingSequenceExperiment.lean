module

public import Joined.PairRoundingExperiment
public import Joined.RoundingFields

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

abbrev RoundingSequenceOutcome (D : PairCutoffSequence) (i : ℕ) :=
  PairRoundingOutcome (Split.pure (D.s.params i) (D.K i)) (D.tests i).count

noncomputable def roundingSequenceWeight (D : PairCutoffSequence) (S : ℕ → ℝ)
    (i : ℕ) (x : RoundingSequenceOutcome D i) :=
  pairRoundingOutcomeWeight (D.tests i) (1/(((4 : ℕ) : ℝ)*S i^2)) x

def roundingSequenceOrder (D : PairCutoffSequence) (noisy : Bool)
    (i : ℕ) (x : RoundingSequenceOutcome D i) :=
  if noisy then pairRoundingRelabel x.1 x.2.2.1 else x.1

noncomputable def roundingSequenceCutoff (D : PairCutoffSequence) (noisy : Bool)
    (i : ℕ) (x : RoundingSequenceOutcome D i) :=
  (D.tests i).cutoff (roundingSequenceOrder D noisy i x) x.2.2.2

noncomputable def roundingSequenceField {D : PairCutoffSequence} (F : RoundingFieldSequence D)
    (noisy : Bool) (i : ℕ) (x : RoundingSequenceOutcome D i) (j : ℤ) :=
  F.value i ((chainOfOrders (roundingSequenceOrder D noisy i x)).row j)

noncomputable def roundingSequenceCentralChange (D : PairCutoffSequence)
    (i : ℕ) (x : RoundingSequenceOutcome D i) :=
  score (D.coeff i) ((chainOfOrders (roundingSequenceOrder D true i x)).row 0)-
    score (D.coeff i) ((chainOfOrders (roundingSequenceOrder D false i x)).row 0)

noncomputable def roundingSequenceNoiseError {D : PairCutoffSequence} (F : RoundingFieldSequence D)
    (i : ℕ) (x : RoundingSequenceOutcome D i) : ℝ :=
  let j := max (roundingSequenceCutoff D false i x) (roundingSequenceCutoff D true i x)
  roundingSequenceField F true i x j-roundingSequenceField F false i x j-
    roundingSequenceCentralChange D i x

end WindowRanks
