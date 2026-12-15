module

public import BollobasScott.RankFourFull.Reduction
public import BollobasScott.RankFourFull.RealWitness

@[expose] public section

/-! Two-color rank four for finite simple hypergraphs. No conditions on hub counts,
degrees, pair codegrees, matching density or shift size. -/
namespace BollobasScott.RankFour

theorem rank_four_finite : FiniteProblem :=
  Full.finite_of_scalar Full.Cert.verified

theorem rank_four : Good 2 1 4 :=
  good_of_finite rank_four_finite

theorem rank_four_published : AsymptoticBound 4 :=
  published_of_finite rank_four_finite

theorem rank_four_uniform : Good 2 4 4 :=
  Full.uniform_of_finite rank_four_finite

theorem rank_four_interval {s r : ℕ} (lo : 1 ≤ s) (hi : r ≤ 4) : Good 2 s r :=
  Full.interval_of_finite rank_four_finite lo hi

end BollobasScott.RankFour
