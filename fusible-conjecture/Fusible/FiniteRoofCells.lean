module

public import Fusible.InfiniteRankGridRoof
public import Fusible.RankExceptionAnchor

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- A finite-rank roof excludes every exceptional fine point in the
whole cell, including points away from any chosen operand path. -/
theorem finite_roof_cell_profile {P X : ℚ} {d through : ℕ} (ih : IH P)
    (x2 : 2≤X) (grid : EnxLimit.Grid X d) (top : X+bit d≤P)
    {n : ℕ} (no : ¬HasLeftRank n (X+bit d)) :
    CellLocalRankHeightProfile X (X+bit d) d through := by
  intro x k i lo hi dk _ g ng rank nRank
  have kl : 0<k := by omega
  have eq : k-1+1=k := Nat.sub_add_cancel kl
  have g' : EnxLimit.Grid x (k-1+1) := eq.symm ▸ g
  rcases earlier_finite_rank_height_or_exception ih x rank.fusible (by linarith) (hi.trans_le top)
    (k-1) g' ng rank nRank with h|⟨_,i2,reach⟩
  · rwa [eq] at h
  · exfalso
    let Y := X+bit d
    have gy : EnxLimit.Grid Y d := gAdd grid (gPow _ _ le_rfl)
    have ne : x+bit k≤Y := gStep g (gUp gy dk.le) hi
    have anchor : InfiniteLeftRank (x+bit k) := reach.right_anchor_all_ranks i2 g ng
    have inside : Y-bit d<x+bit k := by dsimp only [Y]; linarith [bit_pos k]
    exact no (infinite_rank_round_up_to_grid_roof ih gy top inside ne anchor n)

/-- Binary weight determines membership in every cell whose roof has
finite left rank, with no fine-grid cutoff. -/
theorem finite_roof_cell_word_law {P X : ℚ} {d α n : ℕ} (ih : IH P)
    (x2 : 2≤X) (fx : IsFusible X) (grid : EnxLimit.Grid X d) (top : X+bit d≤P)
    (height : hmax X=d+α) (no : ¬HasLeftRank n (X+bit d)) : CellWordLaw (X+bit d) d (α+1) :=
  cell_word_law_of_local_rank_profile (finite_roof_cell_profile ih x2 grid top no)
    (show α≤α from le_rfl) le_rfl le_rfl fx grid le_rfl height

/-- Exact interior price and rank bound without requiring a fine-grid
cutoff when the whole cell has a finite-rank roof. -/
theorem finite_roof_cell_operand {P X x : ℚ} {d α n : ℕ} (ih : IH P)
    (x2 : 2≤X) (fx : IsFusible X) (grid : EnxLimit.Grid X d) (top : X+bit d≤P)
    (height : hmax X=d+α) (no : ¬HasLeftRank n (X+bit d))
    (occ : IsFusible x) (lo : X<x) (hi : x<X+bit d) :
    ∃ m N : ℕ, d<m ∧ N%2=1 ∧ 0<N ∧ X+bit d-x=(N:ℚ)/2^m ∧
      pc N≤α+1 ∧ hmax x+pc N=m+α+1 ∧ ¬HasLeftRank (α+1) x :=
  cell_operand_of_local_rank_profile (finite_roof_cell_profile ih x2 grid top no)
    (show α≤α from le_rfl) le_rfl le_rfl fx grid le_rfl height occ lo hi

/-- An occupied finite-rank roof has exactly the rank prescribed by the
surplus in its left cell. -/
theorem finite_roof_cell_roof_rank {P X : ℚ} {d α n : ℕ} (ih : IH P)
    (x2 : 2≤X) (fx : IsFusible X) (grid : EnxLimit.Grid X d) (top : X+bit d≤P)
    (height : hmax X=d+α) (no : ¬HasLeftRank n (X+bit d)) (roof : IsFusible (X+bit d)) :
    HasLeftRank (α+1) (X+bit d) ∧ ¬HasLeftRank (α+2) (X+bit d) := by
  have law := finite_roof_cell_word_law ih x2 fx grid top height no
  have rank := cell_word_exact_left_rank law (w := []) (by simp [Theorem6.Ordered]) (by simp) (by simp)
    (by simpa using roof)
  simpa using rank

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_roof_cell_profile
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_roof_cell_word_law
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_roof_cell_operand
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_roof_cell_roof_rank
