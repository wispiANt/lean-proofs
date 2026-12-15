-- `LeafMarkTransport`: S3Amplify.MarkLift at the exit data (b = 1), which
-- discharges `AmplifyExit`'s ExitLift.
module

public import Fusible.AmplifyExit
public import Fusible.S3Link

@[expose] public section

/-! # ExitLift, from the compiled projection and lift

The mark lift of amplification.

At b = 1 (`omegaBaseOne`) "stage at least b" is `InfiniteLeftRank`
(`orderedOmegaDerivative_one_iff`), so the higher-visit data (N the first infinite-left-rank
point above a; s the first i with T^i a < 2) are exactly `S3Project.First` and `S3Project.Lag`.
`S3Project.projection` at the witness B = N gives a projection, which is the given one by
`First.unique` and `Lag.unique`. `S3Link.markLift` then gives every `MarkLift` field
(the three window fields included) from IH P and N ≤ P. Nothing is restated. -/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_marktransport
open GapA2 Cell EnxLimit Freeze MinimalFailure
noncomputable section

/-- The exit data at b = 1 is a `Projection` (10): N is the first stage-1 point above a and
s the stage-1 lag. -/
theorem exit_projection {P a N : ℚ} {s : ℕ} (ih : IH P) (la : Limit a) (two : 2 ≤ a)
    (aN : a < N) (NP : N < P) (infN : InfiniteLeftRank N)
    (firstN : ∀ z, a < z → InfiniteLeftRank z → N ≤ z)
    (drop : T^[s] a < 2) (stay : ∀ t < s, 2 ≤ T^[t] a) :
    S3Project.Projection omegaBaseOne a s N := by
  have wN : OrderedOmegaDerivative omegaBaseOne N := (orderedOmegaDerivative_one_iff N).mpr infN
  obtain ⟨s', N', pr, _⟩ := S3Project.projection ih omegaBaseOne la.1
    (show (1:ℚ) ≤ a by linarith) aN NP.le wN
  have fst : S3Project.First omegaBaseOne a N :=
    ⟨aN, wN, fun y ay wy => firstN y ay wy.infinite⟩
  have lag : S3Project.Lag omegaBaseOne a s :=
    ⟨show T^[s] a < (1:ℚ) + 1 by linarith,
     fun i hi => show (1:ℚ) + 1 ≤ T^[i] a by linarith [stay i hi]⟩
  have hN : N' = N := S3Project.First.unique pr.2.1 fst
  have hs : s' = s := S3Project.Lag.unique pr.1 lag
  subst hN hs
  exact pr

/-- **ExitLift (`AmplifyExit`), proved.** `S3Amplify.MarkLift` at the exit of a
core a ≥ 2, with b = 1. -/
theorem exitLift : Leaf_amplifyexit.ExitLift := by
  intro P a N s ih la two aN NP infN firstN drop stay
  exact S3Link.markLift ih la.1 (exit_projection ih la two aN NP infN firstN drop stay) NP.le

/-- The higher-visit leaf `AmplifyExit`, with no open input. -/
theorem amplifyExit : L_highervisit.AmplifyExit :=
  Leaf_amplifyexit.amplifyExit_proved exitLift

/-- The `Integration` slot `HigherVisit`, with no open input. -/
theorem higherVisit : Integration.HigherVisit :=
  L_highervisit.higherVisit_proved amplifyExit

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_marktransport

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_marktransport.exit_projection
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_marktransport.exitLift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_marktransport.amplifyExit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_marktransport.higherVisit
