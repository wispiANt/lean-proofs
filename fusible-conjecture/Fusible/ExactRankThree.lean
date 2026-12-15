module

public import Fusible.RankThreeUpper

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- An occupied point with no left limit germ satisfies Good under the
induction hypothesis. Above three it must be a successor. -/
theorem good_of_left_rank_zero {q : ℚ} (fq : IsFusible q) (ih : IH q)
    (no : ¬HasLeftRank 1 q) : Good q := by
  by_cases q3 : 3<q
  · have sc : IsSucc q := by
      by_contra! lim
      exact no (Limit.hasLeftRank ⟨fq,by linarith,lim⟩)
    have q1 : 1≤q := by linarith
    have bp : 0<base q := by
      have lb := (base_spec q1).2.2 (1:ℚ) R2.one_fus (by linarith)
      linarith
    obtain ⟨p,fp,e⟩ := sc
    change q=S p at e
    rw [e] at q1 bp ih ⊢
    exact good_succ fp q1 bp ih
  · exact good_first_band ⟨q,fq⟩ (by linarith)

/-- Any exact positive left rank at most three satisfies Good under the
first-failure induction hypothesis, at arbitrary numerical magnitude. -/
theorem good_of_exact_small_left_rank {q : ℚ} (ih : IH q) {i : ℕ} (i1 : 0<i) (i3 : i≤3)
    (rank : HasLeftRank i q) (no : ¬HasLeftRank (i+1) q) : Good q := by
  by_cases q3 : 3<q
  · have q2 : 2≤q := by linarith
    have n4 : ¬HasLeftRank 4 q := fun h => no (rank_weaken (by omega) h)
    obtain ⟨d,g,ng⟩ := no_rank_four_exact_grid rank.fusible ih q2 n4
    have r := exact_small_rank_reference ih q2 i3 rank no g ng
    have cap := small_rank_height_upper q3 rank.fusible ih g ng i1 i3 no
    apply good_of_upper rank.fusible (by linarith) ih
    rw [r.2]
    omega
  · exact good_first_band ⟨q,rank.fusible⟩ (by linarith)

theorem good_of_exact_left_rank_one {q : ℚ} (ih : IH q)
    (rank : HasLeftRank 1 q) (n2 : ¬HasLeftRank 2 q) : Good q :=
  good_of_exact_small_left_rank ih (by decide : 0<1) (by decide) rank n2

theorem good_of_exact_left_rank_two {q : ℚ} (ih : IH q)
    (rank : HasLeftRank 2 q) (n3 : ¬HasLeftRank 3 q) : Good q :=
  good_of_exact_small_left_rank ih (by decide : 0<2) (by decide) rank n3

theorem good_of_exact_left_rank_three {q : ℚ} (ih : IH q)
    (rank : HasLeftRank 3 q) (n4 : ¬HasLeftRank 4 q) : Good q :=
  good_of_exact_small_left_rank ih (by decide : 0<3) (by decide) rank n4

theorem first_failure_not_exact_left_rank_three {q : ℚ} (ih : IH q) (failure : ¬ Good q)
    (rank : HasLeftRank 3 q) : HasLeftRank 4 q := by
  by_contra! no
  exact failure (good_of_exact_left_rank_three ih rank no)

/-- Every first failure among the fusible numbers has left rank at least four. -/
theorem first_failure_has_left_rank_four {q : ℚ} (fq : IsFusible q) (ih : IH q)
    (failure : ¬Good q) : HasLeftRank 4 q := by
  have r1 : HasLeftRank 1 q := by
    by_contra! no
    exact failure (good_of_left_rank_zero fq ih no)
  have r2 : HasLeftRank 2 q := by
    by_contra! no
    exact failure (good_of_exact_left_rank_one ih r1 no)
  have r3 : HasLeftRank 3 q := by
    by_contra! no
    exact failure (good_of_exact_left_rank_two ih r2 no)
  exact first_failure_not_exact_left_rank_three ih failure r3

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_of_left_rank_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_of_exact_left_rank_one
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_of_exact_left_rank_two
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_of_exact_left_rank_three
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_failure_not_exact_left_rank_three
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_failure_has_left_rank_four
