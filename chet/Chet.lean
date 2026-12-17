module

public import Chet.Identification
public import Chet.LargeFinal

public section

namespace Chet

theorem nonnegative {m : ℕ} (hm : 0 < m) {h : ℕ → ℝ} (hc : Construction m h) :
    ∀ i j, 0 ≤ matrix m h i j := by
  rcases lt_or_ge m 128 with small | large
  · exact finite_chet hm small hc
  obtain ⟨r,H,A,w⟩ := large_bridge large
  exact of_series hm hc w

/-- Nonvacuity of the recursive specification, including the empty loop at m = 1. -/
theorem exists_parameters {m : ℕ} (hm : 0 < m) : ∃ h : ℕ → ℝ, Construction m h := by
  suffices ∃ (r : ℝ) (H A : Series), SeriesWitness m r H A by
    obtain ⟨r,H,A,w⟩ := this
    exact ⟨_, identifies hm w⟩
  rcases lt_or_ge m 128 with small | large
  · let y := ((m:ℝ)+1)⁻¹
    have hy : 0 < y := by unfold y; positivity
    have hu : y ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    have f : Continuous (fun x : ℝ => x^m) := continuous_id.pow m
    obtain ⟨r,hr,er⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) f.continuousOn
      (show y ∈ Set.Icc ((0:ℝ)^m) ((1:ℝ)^m) by simpa [zero_pow hm.ne'] using And.intro hy.le hu)
    change r^m = y at er
    have rp : 0 < r := hr.1.lt_of_ne fun h => by
      rw [← h,zero_pow hm.ne'] at er
      exact hy.ne er
    exact ⟨r,finite_bridge hm small rp er⟩
  · exact large_bridge large

end Chet
