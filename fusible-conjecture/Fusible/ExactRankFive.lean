module

public import Fusible.RankFiveAssembly
public import Fusible.CellRankWeights
public import Fusible.RankFiveReference
public import Fusible.FirstMissingPartner

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- The low-surplus cell theorem supplies all local deficit comparisons
required by the rank-four and rank-five split argument. -/
theorem fine_rank_cell_law_of_ih {P : ℚ} (ih : IH P) : FineRankCellLaw P := by
  have profile : CellRankHeightProfile P 7 := earlier_cell_rank_height_profile ih 7
  intro X d α x2 fx grid top coarse bound height
  constructor
  · intro x occ lo hi
    obtain ⟨m,N,ml,odd,_,eq,weight,h,no⟩ :=
      low_surplus_cell_operand profile bound (by omega : 7≤d) x2 fx grid top height occ lo hi
    exact ⟨m,N,ml,odd,eq,weight,h,no⟩
  · intro roof
    exact (low_surplus_cell_roof_rank profile bound (by omega : 7≤d) x2 fx grid top height roof).2

private theorem earlier_fine_rank_caps_of_ih {P : ℚ} (ih : IH P) : EarlierFineRankCaps P := by
  intro x x2 xp fx k i fine i5 grid tall
  by_contra! no
  exact (not_le_of_gt tall) (earlier_rank_five_grid_cap ih fx x2 xp fine i5 grid no)

/-- Exact left rank four or five satisfies the canonical height identity
under the first-failure induction hypothesis. -/
theorem good_of_exact_left_rank_four_five {q : ℚ} (ih : IH q) {p : ℕ}
    (p4 : 4≤p) (p5 : p≤5) (rank : HasLeftRank p q) (no : ¬HasLeftRank (p+1) q) :
    Good q := by
  by_contra! bad
  have fq := rank.fusible
  have lo : (3073/1024:ℚ)≤q := by
    by_contra! earlier
    exact bad (good_first_band ⟨q,fq⟩ earlier)
  obtain ⟨m,m11,g,ng⟩ := finite_rank_failure_exact_fine_grid fq bad no
  have ref := exact_rank_five_reference ih (by linarith : 2≤q) p5 rank no m11 g ng
  have upper := rank_four_five_height_upper fq ih (earlier_fine_rank_caps_of_ih ih)
    (fine_rank_cell_law_of_ih ih) (by linarith) (by omega : 7≤m) p4 p5 no g ng
  apply bad
  apply good_of_upper fq (by linarith) ih
  rw [ref.2]
  omega

theorem good_of_exact_left_rank_four {q : ℚ} (ih : IH q)
    (rank : HasLeftRank 4 q) (no : ¬HasLeftRank 5 q) : Good q :=
  good_of_exact_left_rank_four_five ih le_rfl (by decide) rank no

theorem good_of_exact_left_rank_five {q : ℚ} (ih : IH q)
    (rank : HasLeftRank 5 q) (no : ¬HasLeftRank 6 q) : Good q :=
  good_of_exact_left_rank_four_five ih (by decide) le_rfl rank no

/-- Every first failure of the joint membership and height conclusion
has left rank at least six. -/
theorem first_failure_has_left_rank_six {q : ℚ} (fq : IsFusible q) (ih : IH q)
    (failure : ¬Good q) : HasLeftRank 6 q := by
  have rank4 := first_failure_has_left_rank_four fq ih failure
  have rank5 : HasLeftRank 5 q := by
    by_contra! no
    exact failure (good_of_exact_left_rank_four ih rank4 no)
  by_contra! no
  exact failure (good_of_exact_left_rank_five ih rank5 no)

/-- The least missing partner has an immediate predecessor of left rank
at least six. That predecessor is the first failure of Good. -/
theorem first_missing_partner_predecessor_rank_six {q : ℚ} (fq : IsFusible q)
    (fail : MissingPartnerAt q) (first : ∀ t, IsFusible t → t<q → ¬MissingPartnerAt t) :
    ∃ p, IsFusible p ∧ IH p ∧ ¬Good p ∧ HasLeftRank 6 p ∧ q=S p := by
  obtain ⟨p,fp,ih,bad,_,eq⟩ := first_missing_partner_predecessor fq fail first
  exact ⟨p,fp,ih,bad,first_failure_has_left_rank_six fp ih bad,eq⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.fine_rank_cell_law_of_ih
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_of_exact_left_rank_four_five
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_of_exact_left_rank_four
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_of_exact_left_rank_five
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_failure_has_left_rank_six
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_missing_partner_predecessor_rank_six
