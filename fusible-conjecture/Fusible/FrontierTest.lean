module

public import Fusible.FrontierResults
public import Fusible.AffineCanonicalHeight

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
noncomputable section


/-- The next unresolved height is an equality to a known expression. -/
theorem third_cutoff_height_iff :
    Good FrontierRankThreeCutoff ↔ hmax FrontierRankThreeCutoff = hmax R+2 := by
  rw [frontier_rank_three_cutoff_good_iff]
  have gain := frontier_reference_eight_gap.2
  change hmax (R+8*gapOf R)=hmax R+1 at gain
  rw [gain]

/-- This particular dyadic point is the full obstruction to extending the height
identity to the cutoff. Its location uses the earlier height alone. -/
theorem third_cutoff_midpoint_iff :
    Good FrontierRankThreeCutoff ↔
      ¬ IsFusible (FrontierRankThreeCutoff+bit (hmax R+4)) := by
  let y := FrontierRankThreeCutoff
  have one : 1 ≤ y := by
    change 1 ≤ (3073/1024 : ℚ)+4*gapOf R
    linarith [gapOf_pos R]
  have iv := strip_spec one
  have fr : IsFusible (ref y (base y) (idx y)) := membership third_cutoff_is_limit.1 iv good_below_third_limit_cutoff
  have price : hmax (ref y (base y) (idx y))=hmax R+1 := by
    change hmax (T FrontierRankThreeCutoff)=_
    rw [frontier_rank_three_cutoff_reference]
    exact frontier_reference_eight_gap.2
  have mid := midpoint_iff_excess iv third_cutoff_is_limit.1 fr
  rw [price] at mid
  obtain ⟨legal,eq⟩ := Theorem6.window_fusion (v := base y) (q := y) (n := idx y)
    (by simpa [Theorem6.edge,S,sub_self,add_sub_cancel_left] using iv.2.2.2.2.1)
    (by simpa [Theorem6.edge,S,sub_self,add_sub_cancel_left] using iv.2.2.2.2.2)
  have sep := Splits.fuse_lb (Splits.sj_fus iv.1 (idx y+1)).1 fr legal eq.symm
  have lb : hmax (ref y (base y) (idx y))+1 ≤ hmax y := sep.2.2
  rw [price] at lb
  rw [third_cutoff_height_iff]
  change (hmax y=hmax R+2) ↔ ¬ IsFusible (y+bit (hmax R+4))
  change IsFusible (y+bit (hmax R+4)) ↔ hmax R+3 ≤ hmax y at mid
  rw [mid]
  omega

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.third_cutoff_height_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.third_cutoff_midpoint_iff
