module

public import SarvateZhang.StarResidue
public import SarvateZhang.Kernels.Cone16_1
public import SarvateZhang.Kernels.Cone22_1

@[expose] public section

namespace SarvateZhang

/-- The two remaining star sizes below 24 which are four modulo six. -/
theorem countingBound_sixteen_or_twentyTwo {m n lam : ℕ} (h : OpenClass m n lam)
    (hwithin : countingBound m n lam ≤ n - 1)
    (hs : countingBound m n lam = 16 ∨ countingBound m n lam = 22) :
    IsMinimum m n lam (countingBound m n lam) := by
  have hp := (countingBound_spec h).1
  have hres : countingBound m n lam % 6 = 4 := by omega
  obtain ⟨hpar, hbudget, hmod⟩ := countingPred_star_budget_mod_four h hres hwithin hp
  apply isMinimum_of_works h
  apply works_of_starPartition_mod_four h hres (by omega) hwithin
  rcases hs with he | he <;> rw [he] at hbudget hmod ⊢
  · exact cone_16_1 m lam hpar hbudget hmod
  · exact cone_22_1 m lam hpar hbudget hmod

#print axioms countingBound_sixteen_or_twentyTwo

end SarvateZhang
