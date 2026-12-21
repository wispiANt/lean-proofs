module

public import TreeSwitchZero.ScoreReject
public import TreeSwitchZero.EnumerationScore
public import TreeSwitchZero.EnumerationList

@[expose] public section


/-! Complete the first two orders of the shape check. -/
namespace TreeSwitchZero.Enumeration
open Shape Visibility CensusCheck Polynomial

private def edge := fork tip tip
private def path3 := fork tip edge
private def star4 := fork tip path3
private def path4 := fork edge edge

theorem small_cases (rs : List Representative) {n : ℕ} (lo : 3 ≤ n) (hi : n ≤ 4)
    (t : Shape) (ht : t ∈ shapes n) : Classified rs (model t) := by
  have h : t = path3 ∨ t = star4 ∨ t = path4 := by
    have e : ∀ k ∈ [3,4], ∀ u ∈ shapes k, u = path3 ∨ u = star4 ∨ u = path4 := by
      decide +kernel
    exact e n (by simp; omega) t ht
  rcases h with rfl | rfl | rfl
  · apply reject [[0],[-2,0]] (by decide +kernel)
    · decide +kernel
    · rw [score_charpoly]
      norm_num [score,path3,edge,factorsReal,monicPoly,_root_.map_ofNat]
      ring
  · apply reject [[0],[0],[-3,0]] (by decide +kernel)
    · decide +kernel
    · rw [score_charpoly]
      norm_num [score,star4,path3,edge,factorsReal,monicPoly,_root_.map_ofNat]
      ring
  · apply reject [[-1,-1],[-1,1]] (by decide +kernel)
    · decide +kernel
    · rw [score_charpoly]
      norm_num [score,path4,edge,factorsReal,monicPoly,_root_.map_ofNat]
      ring

end TreeSwitchZero.Enumeration
