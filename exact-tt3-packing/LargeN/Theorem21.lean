module

public import LargeN.Theorem32
public import LargeN.Sample
public import LargeN.Conc
public import LargeN.Round
public import LargeN.SpreadRun
public import LargeN.Match
public import LargeN.FracLevel
public import LargeN.ChooseWR
public import LargeN.Stage
public import LargeN.Step5
public import LargeN.Step6
public import LargeN.Step7
public import LargeN.Inside
public import LargeN.Level
public import LargeN.Far

@[expose] public section

/-! # Theorem 2.1 (tournaments far from cyclic), without hypotheses -/

namespace LargeN

/-- The Level Lemma. -/
theorem levelStep : LevelStmt :=
  level (fracLevel frac) (chooseWR (sample bernMoments) (conc chernoff)) (stage (round chernoff))
    (step5 spreadRun) step6 step7 (inside spreadRun matchSpread)

/-- Theorem 2.1. Theorem T is not used. -/
theorem far : Far := far_of_level levelStep

end LargeN
