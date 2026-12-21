module

public import TreeSwitchZero.EnumerationSlice
public import TreeSwitchZero.ScoreSmall
public import TreeSwitchZero.ScoreTest

@[expose] public section


/-! The remaining table check. Only generated shapes passing the
necessary integer tests at 0, 1, 2 and 3 are retained. -/
namespace TreeSwitchZero.Enumeration
open CensusCheck

def survivors (n : ℕ) : List Shape :=
  (shapes n).filter fun t =>
    (decide (n ≠ 22) || decide (4 < largest t)) &&
      [0,1,2,3].all (test n t)

theorem survives {n : ℕ} {t : Shape} (h : t ∈ shapes n) (p : Passes n (model t)) :
    t ∈ survivors n := by
  apply List.mem_filter.mpr
  refine ⟨h,?_⟩
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_,fun x _ => test_sound n t p x⟩
  by_cases e : n = 22
  · subst n
    simp [largest_gt_four h p]
  · simp [e]

def FinalCheck (rs : List Representative) : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 22 → n ≠ 21 → ∀ t ∈ survivors n, Classified rs (model t)

theorem checked_coverage {rs : List Representative} (hc : FinalCheck rs) : Covers rs := by
  apply Classification.covers_of_bounded
  apply coverage
  intro n lo hi skip t ht p
  rcases le_or_gt n 4 with lt | ge
  · exact small_cases rs lo lt t ht
  · exact hc n ge hi skip t (survives ht p)

end TreeSwitchZero.Enumeration
