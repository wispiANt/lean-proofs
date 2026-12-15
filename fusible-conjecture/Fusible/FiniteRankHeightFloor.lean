module

public import Fusible.CoarseFiniteRankResidual
public import Fusible.FiniteRankFineTheorem
public import Fusible.FailureHeight

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- The numerical height floor at a first bad parent and the finite-rank
cell bounds apply simultaneously. This removes complete finite ranks. -/
theorem first_finite_rank_height_sandwich {q : ℚ} {p : ℕ} (ih : IH q)
    (rank : HasLeftRank p q) (no : ¬HasLeftRank (p+1) q) (bad : ¬Good q) :
    hmax q≤rankExceptionGridBound p+p+2 ∧
    ∀ t : ℕ, 3073/1024+(t:ℚ)/2048≤S q → hmax (6145/2048)+t≤rankExceptionGridBound p+p := by
  have fq := rank.fusible
  have lo : (3073/1024:ℚ)≤q := by
    by_contra! small
    exact bad (good_first_band ⟨q,fq⟩ small)
  obtain ⟨p6,m,j,_,mb,_,eq,ng⟩ := first_failure_exact_finite_rank_coarse ih rank no bad
  have gq : EnxLimit.Grid q (m+1) := ⟨(j:ℤ),by simpa using eq⟩
  obtain ⟨a,b,sp,att,_⟩ := first_bad_parent_tall_arm fq ih bad 0
    (by simp; unfold S; linarith [gapOf_pos q])
  have arm {x y : ℚ} (s : Split q x y) : hmax x≤rankExceptionGridBound p+p+1 := by
    by_cases grid : EnxLimit.Grid x (m+1)
    · have range := reflection_rank_split_range s
      have nx : ¬HasLeftRank (p+1) x := fun tall => no (s.value ▸ tall.fuse (j := 0) s.right s.valid)
      have price := earlier_finite_rank_height_cap (p := p) ih (by linarith : 2≤x) range.2
        s.left (le_refl p) (Nat.lt_succ_self _) (gUp grid (Nat.succ_le_succ mb)) nx
      omega
    · have price := (finite_rank_off_grid (by linarith : 3<q) ih (by omega : 4≤p)
        no gq ng s grid).1
      omega
  have upper := max_le (arm sp) (arm sp.swap)
  constructor
  · omega
  · intro t lower
    have floor := (first_bad_parent_height_floor fq ih bad).2 t lower
    omega

/-- Through exact rank twenty-seven, the ceiling for a first failure is
strictly below the mandatory height floor. -/
theorem first_failure_has_left_rank_twenty_eight {q : ℚ}
    (fq : IsFusible q) (ih : IH q) (bad : ¬Good q) : HasLeftRank 28 q := by
  by_contra small
  obtain ⟨p,_,_,_,p27,rank,no,_⟩ := first_failure_bounded_left_rank_coarse
    (n := 27) fq ih small bad
  have upper := (first_finite_rank_height_sandwich ih rank no bad).1
  have bound := rankExceptionGridBound_mono p27
  have at27 : rankExceptionGridBound 27=676 := by decide
  have floor := (first_bad_parent_height_floor fq ih bad).1
  have numeric := first_ref_height_lower
  omega

theorem first_missing_partner_predecessor_rank_twenty_eight {q : ℚ}
    (fq : IsFusible q) (fail : MissingPartnerAt q)
    (first : ∀ t, IsFusible t → t<q → ¬MissingPartnerAt t) :
    ∃ p, IsFusible p ∧ IH p ∧ ¬Good p ∧ HasLeftRank 28 p ∧ q=S p := by
  obtain ⟨p,fp,ih,bad,_,eq⟩ := first_missing_partner_predecessor fq fail first
  exact ⟨p,fp,ih,bad,first_failure_has_left_rank_twenty_eight fp ih bad,eq⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_finite_rank_height_sandwich
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_failure_has_left_rank_twenty_eight
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_missing_partner_predecessor_rank_twenty_eight
