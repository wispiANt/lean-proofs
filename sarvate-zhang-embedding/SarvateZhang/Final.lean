module

public import SarvateZhang.LowerBounds
public import SarvateZhang.ThreeGroups
public import SarvateZhang.GlueMatching
public import SarvateZhang.GlueGap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

theorem universal_upper_bound' {m n lam : ℕ} (h : OpenClass m n lam) :
    Works m n lam ((m - 1) * n + 2) :=
  universal_upper_bound_from_inputs h

private theorem minimum_lt_mn_offset {m n lam k : ℕ} (h : OpenClass m n lam) :
    ∃ s, IsMinimum m n lam s ∧ s < m * n + k := by
  classical
  have hex : ∃ s, Works m n lam s := ⟨_, universal_upper_bound' h⟩
  have hub : Nat.find hex ≤ (m - 1) * n + 2 := Nat.find_min' hex (universal_upper_bound' h)
  have hm : 1 ≤ m := by have := h.1; omega
  have hmn : m * n = (m - 1) * n + n := by
    calc
      m * n = (m - 1 + 1) * n := by rw [Nat.sub_add_cancel hm]
      _ = (m - 1) * n + n := by rw [Nat.add_mul, Nat.one_mul]
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, ?_⟩, ?_⟩
  · intro t ht
    exact Nat.find_min' hex ht
  · have := h.2.2.1
    omega

theorem minimum_lt_mn_add_one' {m n lam : ℕ} (h : OpenClass m n lam) (hm : m % 6 = 3) :
    ∃ s, IsMinimum m n lam s ∧ s < m * n + 1 := by
  exact minimum_lt_mn_offset h

theorem minimum_lt_mn_add_three' {m n lam : ℕ} (h : OpenClass m n lam) (hm : m % 6 = 1) :
    ∃ s, IsMinimum m n lam s ∧ s < m * n + 3 := by
  exact minimum_lt_mn_offset h

theorem minimum_eq_two_iff' {m n lam : ℕ} (h : OpenClass m n lam) :
    IsMinimum m n lam 2 ↔ TwoPointCondition m lam := by
  constructor
  · intro hmin
    exact two_point_necessary h hmin.1
  · intro h₂
    refine ⟨works_two h h₂, ?_⟩
    intro s hs
    change Works m n lam s at hs
    have he := works_even_extra h hs
    have hz : s ≠ 0 := by rintro rfl; exact not_works_zero h hs
    omega

theorem minimum_eq_four_iff' {m n lam : ℕ} (h : OpenClass m n lam) :
    IsMinimum m n lam 4 ↔ ¬ TwoPointCondition m lam ∧ m ≤ 2 * lam := by
  constructor
  · intro hmin
    refine ⟨?_, four_point_necessary h hmin.1⟩
    intro h₂
    have hle : 4 ≤ 2 := hmin.2 (show Works m n lam 2 from works_two h h₂)
    omega
  · rintro ⟨h₂, h₄⟩
    refine ⟨works_four h h₄, ?_⟩
    intro s hs
    change Works m n lam s at hs
    have he := works_even_extra h hs
    have hz : s ≠ 0 := by rintro rfl; exact not_works_zero h hs
    have hne : s ≠ 2 := by rintro rfl; exact h₂ (two_point_necessary h hs)
    omega

/-- The double-star construction attains the six-point minimum. -/
theorem index_one_three_groups' {n : ℕ} (h : OpenClass 3 n 1) :
    IsMinimum 3 n 1 6 := by
  refine ⟨works_three_groups h.2.2.1, ?_⟩
  intro s hs
  change Works 3 n 1 s at hs
  have hr := (works_extra_residues h hs).1 (by decide)
  have hz : s ≠ 0 := by rintro rfl; exact not_works_zero h hs
  have hne : s ≠ 4 := by
    rintro rfl
    have := four_point_necessary h hs
    omega
  omega

theorem higher_index_three_groups' {n lam : ℕ} (h : OpenClass 3 n lam) (hlam : 5 ≤ lam) :
    IsMinimum 3 n lam 4 := by
  apply (minimum_eq_four_iff' h).2
  refine ⟨fun h₂ => ?_, by omega⟩
  have := h₂.1
  omega

/-- Only the large-group-size branch uses the matching construction. -/
theorem index_one_groups_mod_one' {m n : ℕ} (h : OpenClass m n 1) (hm : m % 6 = 1) :
    IsMinimum m n 1 (if n ≤ m then (m - 1) * n + 2 else m + 1) := by
  by_cases hn : n ≤ m
  · rw [if_pos hn]
    exact ⟨universal_upper_bound' h, fun _ hs => index_one_small_mod_one_lower h hn hs⟩
  · rw [if_neg hn]
    have hlarge : m + 4 ≤ n := by have := h.2.2.1; omega
    exact ⟨works_mod_one_large hm h.2.2.1 hlarge, fun _ hs => index_one_extra_ge_add_one h hs⟩

/-- Only the large-group-size branch uses the star-and-matching construction. -/
theorem index_one_groups_mod_three' {m n : ℕ} (h : OpenClass m n 1)
    (hm : m % 6 = 3) (hm9 : 9 ≤ m) :
    IsMinimum m n 1 (if n ≤ m + 2 then (m - 1) * n + 2 else m + 7) := by
  by_cases hn : n ≤ m + 2
  · rw [if_pos hn]
    exact ⟨universal_upper_bound' h, fun _ hs => index_one_small_mod_three_lower h hm hm9 hn hs⟩
  · rw [if_neg hn]
    have hlarge : m + 8 ≤ n := by have := h.2.2.1; omega
    exact ⟨works_mod_three_large hm9 hm h.2.2.1 hlarge,
      fun _ hs => index_one_mod_three_extra_ge_add_seven h hm hm9 hs⟩

local instance (m lam : ℕ) : Decidable (TwoPointCondition m lam) := by
  unfold TwoPointCondition
  infer_instance

theorem five_points_per_group' {m lam : ℕ} (h : OpenClass m 5 lam) :
    IsMinimum m 5 lam
      (if TwoPointCondition m lam then 2 else
        if m ≤ 2 * lam then 4 else
        if m = 3 then 6 else (m - 1) * 5 + 2) := by
  by_cases h₂ : TwoPointCondition m lam
  · rw [if_pos h₂]
    exact (minimum_eq_two_iff' h).2 h₂
  rw [if_neg h₂]
  by_cases h₄ : m ≤ 2 * lam
  · rw [if_pos h₄]
    exact (minimum_eq_four_iff' h).2 ⟨h₂, h₄⟩
  rw [if_neg h₄]
  by_cases hm : m = 3
  · rw [if_pos hm]
    subst m
    have hl : lam = 1 := by have := h.2.2.2; omega
    subst lam
    exact index_one_three_groups' h
  · rw [if_neg hm]
    have hm7 : 7 ≤ m := by have := h.1; have := h.2.1; omega
    exact ⟨universal_upper_bound' h, fun _ hs => five_points_lower h hm7 h₂ h₄ hs⟩

#print axioms universal_upper_bound'
#print axioms minimum_lt_mn_add_one'
#print axioms minimum_lt_mn_add_three'
#print axioms minimum_eq_two_iff'
#print axioms minimum_eq_four_iff'
#print axioms index_one_three_groups'
#print axioms higher_index_three_groups'
#print axioms index_one_groups_mod_one'
#print axioms index_one_groups_mod_three'
#print axioms five_points_per_group'

end SarvateZhang
