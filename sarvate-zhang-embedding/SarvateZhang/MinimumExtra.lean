module

public import SarvateZhang.CountingAttainment
public import SarvateZhang.Final

@[expose] public section

namespace SarvateZhang

attribute [local instance] twoPointDecidable

/-- The exact-size formula for the Sarvate–Zhang open class. -/
def minimumExtra (m n lam : ℕ) : ℕ :=
  if lam = 1 then
    if m = 3 then 6
    else if m % 6 = 1 then (if n ≤ m then (m - 1) * n + 2 else m + 1)
    else (if n ≤ m + 2 then (m - 1) * n + 2 else m + 7)
  else if n = 5 then
    if TwoPointCondition m lam then 2
    else if m ≤ 2 * lam then 4
    else if m = 3 then 6
    else (m - 1) * 5 + 2
  else countingBound m n lam

/-- All other cases reduce to attainment for sizes in the old-point range
starting at six. -/
theorem minimumExtra_of_middle_attainment
    (middle : ∀ {m n lam : ℕ}, OpenClass m n lam → 11 ≤ n → 5 ≤ lam →
      6 ≤ countingBound m n lam → countingBound m n lam ≤ n - 1 →
      Works m n lam (countingBound m n lam))
    {m n lam : ℕ} (h : OpenClass m n lam) : IsMinimum m n lam (minimumExtra m n lam) := by
  have hm := h.2.1
  have hn := h.2.2.1
  have hl := h.2.2.2
  by_cases hlamOne : lam = 1
  · subst lam
    by_cases hm3 : m = 3
    · subst m
      simpa [minimumExtra] using index_one_three_groups' h
    by_cases hm1 : m % 6 = 1
    · simpa [minimumExtra, hm3, hm1] using index_one_groups_mod_one' h hm1
    · simpa [minimumExtra, hm3, hm1] using
        index_one_groups_mod_three' h (by omega) (by have := h.1; omega)
  by_cases hn5 : n = 5
  · subst n
    by_cases h2 : TwoPointCondition m lam <;>
      simpa [minimumExtra, hlamOne, h2] using five_points_per_group' h
  rw [minimumExtra, ite_eq_right hlamOne, ite_eq_right hn5]
  have hn11 : 11 ≤ n := by omega
  have hl5 : 5 ≤ lam := by omega
  by_cases habove : n - 1 < countingBound m n lam
  · exact countingBound_large_minimum h hn11 hl5 habove
  apply isMinimum_of_works h
  by_cases h2 : countingBound m n lam = 2
  · exact countingBound_two_works h h2
  by_cases h4 : countingBound m n lam = 4
  · exact countingBound_four_works h h4
  have hpos := (countingBound_spec h).2.1
  have heven := (countingBound_spec h).1.1
  exact middle h hn11 hl5 (by omega) (by omega)

#print axioms minimumExtra_of_middle_attainment

end SarvateZhang
