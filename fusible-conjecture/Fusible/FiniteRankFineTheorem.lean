module

public import Fusible.AllFiniteRankProfile
public import Fusible.ExactRankFive
public import Fusible.FineRankReflection

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- Every exact finite rank satisfies Good beyond the rank-dependent
exceptional grid. -/
theorem good_of_fine_exact_finite_left_rank {q : ℚ} {m p : ℕ} (ih : IH q)
    (q3 : 3<q) (p4 : 4≤p) (fine : rankExceptionGridBound p<m)
    (rank : HasLeftRank p q) (no : ¬HasLeftRank (p+1) q)
    (grid : EnxLimit.Grid q (m+1)) (ng : ¬EnxLimit.Grid q m) : Good q := by
  have caps : EarlierFineRankCapsThrough q (rankExceptionGridBound p+1) p := by
    intro x x2 xq fx k i fine ip g tall
    by_contra! nr
    exact (not_le_of_gt tall) (earlier_finite_rank_height_cap ih x2 xq fx ip
      (by omega : rankExceptionGridBound p<k) g nr)
  exact good_of_exact_left_rank_on_fine_grid ih q3 p4 (by omega) caps
    (earlier_finite_cell_rank_profile ih p) rank no grid ng

/-- The first failure at exact finite rank `p` would be confined to a
finite, explicit numerator and denominator search. -/
theorem first_failure_exact_finite_rank_coarse {q : ℚ} {p : ℕ} (ih : IH q)
    (rank : HasLeftRank p q) (no : ¬HasLeftRank (p+1) q) (bad : ¬Good q) :
    6≤p ∧ ∃ m j : ℕ, 11≤m ∧ m≤rankExceptionGridBound p ∧ j<(m+2)*2^m ∧
      q=(j:ℚ)/2^(m+1) ∧ ¬EnxLimit.Grid q m := by
  have fq := rank.fusible
  have p6 : 6≤p := by
    by_contra! small
    exact no (rank_weaken (by omega) (first_failure_has_left_rank_six fq ih bad))
  have qlo : (3073/1024:ℚ)≤q := by
    by_contra! earlier
    exact bad (good_first_band ⟨q,fq⟩ earlier)
  obtain ⟨m,m11,g,ng⟩ := finite_rank_failure_exact_fine_grid fq bad no
  have mBound : m≤rankExceptionGridBound p := by
    by_contra! fine
    exact bad (good_of_fine_exact_finite_left_rank ih (by linarith) (by omega)
      fine rank no g ng)
  obtain ⟨j,jBound,eq⟩ := finite_rank_grid_numerator_bound g (by linarith) no
  exact ⟨p6,m,j,m11,mBound,jBound,eq,ng⟩

/-- The same finite search applies when only an upper bound on the left
rank of the first failure is known. -/
theorem first_failure_bounded_left_rank_coarse {q : ℚ} {n : ℕ}
    (fq : IsFusible q) (ih : IH q) (no : ¬HasLeftRank (n+1) q) (bad : ¬Good q) :
    ∃ p m j : ℕ, 6≤p ∧ p≤n ∧ HasLeftRank p q ∧ ¬HasLeftRank (p+1) q ∧
      11≤m ∧ m≤rankExceptionGridBound p ∧ j<(m+2)*2^m ∧
      q=(j:ℚ)/2^(m+1) ∧ ¬EnxLimit.Grid q m := by
  classical
  let existsFailureRank : ∃ a, ¬HasLeftRank (a+1) q := ⟨n,no⟩
  let p := Nat.find existsFailureRank
  have pn : p≤n := Nat.find_min' existsFailureRank no
  have nn : ¬HasLeftRank (p+1) q := Nat.find_spec existsFailureRank
  have rp : HasLeftRank p q := by
    by_cases zero : p=0
    · rw [zero]
      exact fq
    · have least := Nat.find_min existsFailureRank (show p-1<p by omega)
      simpa only [Nat.sub_add_cancel (show 1≤p by omega),not_not] using least
  obtain ⟨p6,m,j,ms,mb,jb,eq,ng⟩ := first_failure_exact_finite_rank_coarse ih rp nn bad
  exact ⟨p,m,j,p6,pn,rp,nn,ms,mb,jb,eq,ng⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_of_fine_exact_finite_left_rank
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_failure_exact_finite_rank_coarse
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_failure_bounded_left_rank_coarse
