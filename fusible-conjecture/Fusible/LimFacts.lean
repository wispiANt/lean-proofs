module
public import Fusible.RangeC

@[expose] public section

/-! Limits below `13/8`: the two consecutive chains of runs starting at `1` and `3/2`. -/

namespace FusibleNumber.LimFacts

open GapA2 Cell RunWords FusibleNumber.Splits

/-- `Y i` is the `Y_(i+1)`, so `Y 0 = 1`. -/
def Y (i : ℕ) : ℚ := 3 / 2 - 1 / 2 ^ (i + 1)

/-- `X i` is the `X_(i+3)`, so `X 0 = 3/2`. -/
def X (i : ℕ) : ℚ := 13 / 8 - 1 / 2 ^ (i + 3)

private theorem one_limit : IsFusible (1 : ℚ) ∧ 0 < (1 : ℚ) ∧ ¬ IsSucc 1 := by
  rw [← SE1.one_eq]
  exact SE1.runlim_ns IsFusible.zero

private theorem one_chain_top : (1 : ℚ) + 4 * gapOf 1 = 3 / 2 := by
  norm_num [gapOf, R2.hmax_one_eq]

private theorem three_halves_chain_top : (3 / 2 : ℚ) + 4 * gapOf (3 / 2) = 13 / 8 := by
  norm_num [gapOf, RangeC.hmax_three_halves]

private theorem three_halves_limit : IsFusible (3 / 2 : ℚ) ∧ 0 < (3 / 2 : ℚ) ∧ ¬ IsSucc (3 / 2) := by
  have ⟨hF, h0, hn⟩ := one_limit
  refine ⟨?_, by norm_num, ?_⟩
  · rw [← one_chain_top]; exact SE1.chain_top_fus hF h0 hn
  · rw [← one_chain_top]; exact SE1.chain_top_ns hF h0 hn

private theorem chain_Y (i : ℕ) :
    (1 : ℚ) + 4 * gapOf 1 - 4 * gapOf 1 / 2 ^ i = Y i := by
  unfold Y
  rw [one_chain_top, pow_succ]
  norm_num [gapOf, R2.hmax_one_eq]
  field_simp

private theorem chain_X (i : ℕ) :
    (3 / 2 : ℚ) + 4 * gapOf (3 / 2) - 4 * gapOf (3 / 2) / 2 ^ i = X i := by
  unfold X
  rw [three_halves_chain_top, pow_add]
  norm_num [gapOf, RangeC.hmax_three_halves]
  field_simp

/-- Each `Y` is a positive fusible non-successor, of height `2 + i`. -/
theorem Y_facts (i : ℕ) : IsFusible (Y i) ∧ 0 < Y i ∧ ¬ IsSucc (Y i) ∧ hmax (Y i) = 2 + i := by
  simpa only [chain_Y, R2.hmax_one_eq] using SE1.chain_pts one_limit.1 one_limit.2.1 one_limit.2.2 i

/-- Each `X` is a positive fusible non-successor, of height `4 + i`. -/
theorem X_facts (i : ℕ) : IsFusible (X i) ∧ 0 < X i ∧ ¬ IsSucc (X i) ∧ hmax (X i) = 4 + i := by
  simpa only [chain_X, RangeC.hmax_three_halves] using
    SE1.chain_pts three_halves_limit.1 three_halves_limit.2.1 three_halves_limit.2.2 i

private theorem sj_gap (P : ℚ) (j : ℕ) : sj P j = P + 2 * gapOf P * (1 - 1 / 2 ^ j) := by
  rw [sj_eq, ← two_gapOf]
  ring

private theorem run_base_of_not_succ {P a : ℚ} (hP : IsFusible P) (hn : ¬ IsSucc a) {j : ℕ}
    (he : a = sj P j) : a = P := by
  cases j with
  | zero => rwa [sj_zero] at he
  | succ j =>
    rw [sj_succ hP j] at he
    exact (hn ⟨sj P j, (sj_fus hP j).1, he⟩).elim

private theorem chain_limit {P a : ℚ} (hP : IsFusible P) (hpos : 0 < P) (hns : ¬ IsSucc P)
    (ha : IsFusible a) (hn : ¬ IsSucc a) (hlo : P ≤ a) (hhi : a < P + 4 * gapOf P) :
    ∃ i : ℕ, a = P + 4 * gapOf P - 4 * gapOf P / 2 ^ i := by
  obtain ⟨i, j, he, -⟩ := SE1.chain_mem hP hpos hns ha hlo hhi
  obtain ⟨hF, -, -, hh⟩ := SE1.chain_pts hP hpos hns i
  refine ⟨i, run_base_of_not_succ hF hn (j := j) ?_⟩
  rw [sj_gap, SE1.gap_pow i hh]
  exact he

/-- The positive fusible non-successors below `13/8` are exactly the two chains. -/
theorem limits_below_thirteen_eighths {x : ℚ} :
    (IsFusible x ∧ 0 < x ∧ ¬ IsSucc x ∧ x < 13 / 8) ↔ (∃ i, x = Y i) ∨ ∃ i, x = X i := by
  constructor
  · rintro ⟨hx, hpos, hns, hlt⟩
    have h1 : 1 ≤ x := by
      by_contra! h
      obtain ⟨j, hj, -⟩ := SE1.run_mem IsFusible.zero hx hpos.le (SE1.one_eq.symm ▸ h)
      rw [← sj_gap] at hj
      exact hpos.ne' (run_base_of_not_succ IsFusible.zero hns hj)
    rcases lt_or_ge x (3 / 2) with h | h
    · obtain ⟨i, hi⟩ := chain_limit one_limit.1 one_limit.2.1 one_limit.2.2 hx hns h1 (one_chain_top.symm ▸ h)
      exact Or.inl ⟨i, hi.trans (chain_Y i)⟩
    · obtain ⟨i, hi⟩ := chain_limit three_halves_limit.1 three_halves_limit.2.1 three_halves_limit.2.2
        hx hns h (three_halves_chain_top.symm ▸ hlt)
      exact Or.inr ⟨i, hi.trans (chain_X i)⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨hF, h0, hn, -⟩ := Y_facts i
      have hY : Y i < 3 / 2 := sub_lt_self _ (by positivity)
      exact ⟨hF, h0, hn, hY.trans (by norm_num)⟩
    · obtain ⟨hF, h0, hn, -⟩ := X_facts i
      exact ⟨hF, h0, hn, sub_lt_self _ (by positivity)⟩

private theorem condC_chain_succ {P : ℚ} (hP : IsFusible P) (hpos : 0 < P) (hns : ¬ IsSucc P)
    (i n : ℕ) : CondC (P + 4 * gapOf P - 4 * gapOf P / 2 ^ (i + 1)) n := by
  obtain ⟨hF, h0, hn, hh⟩ := SE1.chain_pts hP hpos hns i
  have hC := condC_runLimit hF h0 hn n
  have hg := SE1.gap_pow i hh
  rw [hg] at hC
  convert hC using 2
  rw [pow_succ]
  field_simp
  ring

/-- Condition C holds at every positive limit base below `13/8` except `3/2`, for every `n`. -/
theorem condC_below_thirteen_eighths {x : ℚ} (hx : IsFusible x) (hpos : 0 < x)
    (hns : ¬ IsSucc x) (hlt : x < 13 / 8) (hne : x ≠ 3 / 2) (n : ℕ) : CondC x n := by
  rcases limits_below_thirteen_eighths.mp ⟨hx, hpos, hns, hlt⟩ with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases i with
    | zero => rw [show Y 0 = 1 by norm_num [Y]]; exact condC_one n
    | succ i => rw [← chain_Y]; exact condC_chain_succ one_limit.1 one_limit.2.1 one_limit.2.2 i n
  · cases i with
    | zero => exact (hne (by norm_num [X])).elim
    | succ i =>
      rw [← chain_X]
      exact condC_chain_succ three_halves_limit.1 three_halves_limit.2.1 three_halves_limit.2.2 i n

end FusibleNumber.LimFacts
