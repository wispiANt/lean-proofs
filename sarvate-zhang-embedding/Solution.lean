module

public import SarvateZhang.Final
public import SarvateZhang.Thirteen
public import SarvateZhang.CompleteMinimum

public section

namespace SarvateZhang

theorem universal_upper_bound {m n lam : ℕ} (h : OpenClass m n lam) :
    Works m n lam ((m - 1) * n + 2) :=
  universal_upper_bound' h

theorem minimum_lt_mn_add_one {m n lam : ℕ} (h : OpenClass m n lam) (hm : m % 6 = 3) :
    ∃ s, IsMinimum m n lam s ∧ s < m * n + 1 :=
  minimum_lt_mn_add_one' h hm

theorem minimum_lt_mn_add_three {m n lam : ℕ} (h : OpenClass m n lam) (hm : m % 6 = 1) :
    ∃ s, IsMinimum m n lam s ∧ s < m * n + 3 :=
  minimum_lt_mn_add_three' h hm

theorem index_one_three_groups {n : ℕ} (h : OpenClass 3 n 1) :
    IsMinimum 3 n 1 6 :=
  index_one_three_groups' h

theorem index_one_groups_mod_one {m n : ℕ} (h : OpenClass m n 1) (hm : m % 6 = 1) :
    IsMinimum m n 1 (if n ≤ m then (m - 1) * n + 2 else m + 1) :=
  index_one_groups_mod_one' h hm

theorem index_one_groups_mod_three {m n : ℕ} (h : OpenClass m n 1)
    (hm : m % 6 = 3) (hm9 : 9 ≤ m) :
    IsMinimum m n 1 (if n ≤ m + 2 then (m - 1) * n + 2 else m + 7) :=
  index_one_groups_mod_three' h hm hm9

theorem higher_index_three_groups {n lam : ℕ} (h : OpenClass 3 n lam) (hlam : 5 ≤ lam) :
    IsMinimum 3 n lam 4 :=
  higher_index_three_groups' h hlam

attribute [local instance] twoPointDecidable

theorem five_points_per_group {m lam : ℕ} (h : OpenClass m 5 lam) :
    IsMinimum m 5 lam
      (if TwoPointCondition m lam then 2 else
        if m ≤ 2 * lam then 4 else
        if m = 3 then 6 else (m - 1) * 5 + 2) :=
  five_points_per_group' h

theorem minimum_eq_two_iff {m n lam : ℕ} (h : OpenClass m n lam) :
    IsMinimum m n lam 2 ↔ TwoPointCondition m lam :=
  minimum_eq_two_iff' h

theorem minimum_eq_four_iff {m n lam : ℕ} (h : OpenClass m n lam) :
    IsMinimum m n lam 4 ↔ ¬ TwoPointCondition m lam ∧ m ≤ 2 * lam :=
  minimum_eq_four_iff' h

theorem thirteen_groups_index_five {n : ℕ} (h : OpenClass 13 n 5) (hn : 11 ≤ n) :
    IsMinimum 13 n 5 8 :=
  thirteen_groups_index_five' h hn

/-- The exact minimum for every input in the Sarvate–Zhang open class. -/
theorem exact_minimum {m n lam : ℕ} (h : OpenClass m n lam) :
    IsMinimum m n lam (minimumExtra m n lam) :=
  sarvateZhangMinimum h

#print axioms exact_minimum

end SarvateZhang
