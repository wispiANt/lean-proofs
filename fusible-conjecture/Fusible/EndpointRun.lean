module

public import Fusible.FirstFrontier

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- The right endpoint of the successor run starting at the first frontier,
expressed using only the height of its known reference. -/
def EndpointRunCutoff : ℚ := 3073/1024 + gapOf (6145/2048)

private theorem endpoint_run_cutoff_eq
    (height : hmax (3073/1024:ℚ) = hmax (6145/2048:ℚ)+1) :
    EndpointRunCutoff = (3073/1024:ℚ) + 2*gapOf (3073/1024) := by
  unfold EndpointRunCutoff
  rw [SE1.gap_two height.symm]

/-- The larger cutoff is itself fusible and is a limit. -/
theorem endpoint_run_cutoff_limit
    (height : hmax (3073/1024:ℚ) = hmax (6145/2048:ℚ)+1) :
    Limit EndpointRunCutoff := by
  rw [endpoint_run_cutoff_eq height]
  exact SE1.runlim_ns frontier_occ

/-- There is a fusible successor strictly between the original endpoint
and the larger cutoff. -/
theorem endpoint_first_successor_inside
    (height : hmax (3073/1024:ℚ) = hmax (6145/2048:ℚ)+1) :
    IsFusible (S (3073/1024)) ∧ (3073/1024:ℚ) < S (3073/1024) ∧
      S (3073/1024) < EndpointRunCutoff := by
  rw [endpoint_run_cutoff_eq height]
  exact ⟨(succ_eq frontier_occ).1, by unfold S; linarith [gapOf_pos (3073/1024)],
    by unfold S; linarith [gapOf_pos (3073/1024)]⟩

/-- The endpoint height identity supplies Good at the endpoint. Every
occupied point before the run limit then follows by the successor step. -/
theorem good_below_endpoint_run
    (height : hmax (3073/1024:ℚ) = hmax (6145/2048:ℚ)+1) :
    ∀ q : ℚ, IsFusible q → q < EndpointRunCutoff → Good q := by
  suffices key : ∀ s : {q : ℚ // IsFusible q}, s.val < EndpointRunCutoff → Good s.val by
    exact fun q fq lt => key ⟨q,fq⟩ lt
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro lt
    have ih : IH s.val := fun t ft tl => rec ⟨t,ft⟩ tl (tl.trans lt)
    rcases lt_trichotomy s.val (3073/1024:ℚ) with below|eq|above
    · exact good_first_band s below
    · rw [eq] at ih ⊢
      apply good_of_upper frontier_occ (by norm_num) ih
      have e : T (3073/1024:ℚ) = 6145/2048 := (T_eq frontier_window).trans frontier_reference
      rw [e,height]
    · rw [endpoint_run_cutoff_eq height, Splits.two_gap] at lt
      obtain ⟨j,e,_⟩ := run_char frontier_occ s.property above.le lt
      change s.val = Splits.sj (3073/1024:ℚ) j at e
      cases j with
      | zero =>
        rw [RunWords.sj_zero] at e
        exact (ne_of_gt above e).elim
      | succ j =>
        rw [RunWords.sj_succ frontier_occ] at e
        change s.val = S (Splits.sj (3073/1024) j) at e
        have s1 : 1 ≤ s.val := by linarith
        have vp : 0 < base s.val := by
          have tw := (base_spec s1).2.2 2 Band.two_limit'.1 (by linarith)
          exact lt_of_lt_of_le (by norm_num) tw
        rw [e] at s1 vp ih ⊢
        exact good_succ (Splits.sj_fus frontier_occ j).1 s1 vp ih

/-- Conjecture 7.1 through the run limit, inclusive. At the limit the
membership theorem uses the strict Good result for earlier fusibles. -/
theorem conj_7_1_through_endpoint_run
    (height : hmax (3073/1024:ℚ) = hmax (6145/2048:ℚ)+1)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (fq : IsFusible q)
    (qbound : q ≤ EndpointRunCutoff) : IsFusible (partner x y q n) := by
  exact membership fq iv fun t ft lt => good_below_endpoint_run height t ft (lt.trans_le qbound)

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.endpoint_run_cutoff_limit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.endpoint_first_successor_inside
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_below_endpoint_run
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_through_endpoint_run
