module

public import BollobasScott.RankFourFull.RowPolys

@[expose] public section

namespace BollobasScott.RankFour.Full.Cert
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def checked (h j : ℕ) (S : ℤ) :=
  pass (multi h j 0 S) && pass (multi h j 1 S) && allSavings h j S

theorem rows_checked {h j : ℕ} {S : ℝ} (row : smallRow h S)
    (lo : 2 ≤ j) (hi : j+h ≤ 4) :
    ∃ z : ℤ, S = (z:ℝ) ∧ checked h j z = true := by
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩
  · refine ⟨0,by norm_num,?_⟩
    rcases (show j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl <;> decide +kernel
  · refine ⟨-1,by norm_num,?_⟩
    rcases (show j = 2 ∨ j = 3 by omega) with rfl|rfl <;> decide +kernel
  · refine ⟨1,by norm_num,?_⟩
    rcases (show j = 2 ∨ j = 3 by omega) with rfl|rfl <;> decide +kernel
  · refine ⟨-2,by norm_num,?_⟩
    rw [show j = 2 by omega]; decide +kernel
  · refine ⟨0,by norm_num,?_⟩
    rw [show j = 2 by omega]; decide +kernel
  · refine ⟨2,by norm_num,?_⟩
    rw [show j = 2 by omega]; decide +kernel

/-- Regression test. Reversing the sign of the premium residual fails. -/
example : test 0 128 (-lowPoly) = false := by decide +kernel

end
end BollobasScott.RankFour.Full.Cert
