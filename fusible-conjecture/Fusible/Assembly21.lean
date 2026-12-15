module
public import Fusible.GapARange
public import Fusible.LimFacts
public import Fusible.RunLow32
public import Fusible.UpperRange

@[expose] public section

namespace FusibleNumber.Assembly21

open FusibleNumber GapA2 Splits RunWords

/-- The entry cases already covered by `UpperRange.upper_frame01`. -/
def EarlyEntry (x r b : ℚ) : Prop :=
  x + 1 - 2 * gapOf x ≤ b ∨ ∃ p, IsFusible p ∧ 0 < p ∧ x = p + gapOf p ∧ IsBase r p ∧
    InW p b ∧ b ≤ x + 1 - 2 * gapOf x

/-- The remaining upper-child bound: only HIGH splits below the cutoff, excluding
both the impossible corner and the entry cases already proved. -/
def HighUpper21 : Prop :=
  ∀ {x r a b : ℚ} {n : ℕ}, High x n r a b → IH (uOf x n r) →
    uOf x n r < 21 / 8 → x < 13 / 8 →
    a ≠ x + 4 * gapOf x - 1 / 2 ^ hmax r → ¬ EarlyEntry x r b → hmax b ≤ hmax r

private theorem base_lt {x r : ℚ} {n : ℕ} (hS : Setting x n r)
    (hu : uOf x n r < 21 / 8) : x < 13 / 8 := by
  have hH := H_le_gap x hS.hn
  unfold uOf at hu
  linarith [hS.hrlo]

private theorem sj_at_zero (j : ℕ) : sj 0 j = 1 - 1 / 2 ^ j := by
  rw [sj_eq, hmax_zero]
  norm_num

/-- At base zero the partner is a successor. At the endpoint a RUN split would
put the other child strictly between consecutive run points below 1. -/
private theorem zero_nonHigh {r a b : ℚ} {n : ℕ} (hS : Setting 0 n r) (hIH : IH (uOf 0 n r))
    (ha : IsFusible a) (hb : IsFusible b) (hab : |a - b| < 1)
    (hsum : a + b = sj 0 n + r) (hz : a < 0 + 2 * gapOf 0) :
    hmax a ≤ hmax r ∧ hmax b ≤ hmax r := by
  have hrs : IsSucc r := by
    obtain ⟨k, hk⟩ := lt_one_iff hS.hr (by simpa using hS.hrhi)
    cases k with
    | zero => norm_num at hk; linarith [hS.rpos]
    | succ k =>
      refine ⟨sj 0 k, (sj_fus IsFusible.zero k).1, ?_⟩
      rwa [← sj_succ IsFusible.zero, sj_at_zero]
  by_cases hE : r = 0 + 1 - 1 / 2 ^ (hmax 0 + n)
  swap
  · exact succ_r_bound hS hIH hrs hE ha hb hab hsum
  rcases split_cases hS ha hab hsum with h | ⟨j, hj, rfl⟩
  · exact (not_le.mpr hz h).elim
  rcases lt_trichotomy j n with h | rfl | h
  · exact classA hS hIH hj h hb hsum
  · have : b = r := by linarith
    rw [this]
    exact ⟨can_height hS, le_rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hS.hn; omega⟩
    have hr : r = 1 - 1 / 2 ^ (k + 1) := by simpa [hmax_zero] using hE
    simp only [sj_at_zero] at hsum
    have hjlt : (1 : ℚ) / 2 ^ j < 1 / 2 ^ (k + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) h)
    have hjpos : (0 : ℚ) < 1 / 2 ^ j := by positivity
    have hp : (1 : ℚ) / 2 ^ k = 2 * (1 / 2 ^ (k + 1)) := by rw [pow_succ]; field_simp
    exfalso
    apply gap (sj_fus IsFusible.zero k).1 b hb
    change sj 0 k < b ∧ b < sj 0 k + gapOf (sj 0 k)
    rw [← sj_succ IsFusible.zero, sj_at_zero k, sj_at_zero (k + 1)]
    constructor <;> linarith

private theorem nonHigh21 {x r a b : ℚ} {n : ℕ} (hS : Setting x n r) (hIH : IH (uOf x n r))
    (hx : x < 13 / 8) (ha : IsFusible a) (hb : IsFusible b) (hab : |a - b| < 1)
    (hsum : a + b = sj x n + r) (hz : a < x + 2 * gapOf x) :
    hmax a ≤ hmax r ∧ hmax b ≤ hmax r := by
  by_cases h0 : x = 0
  · subst x; exact zero_nonHigh hS hIH ha hb hab hsum hz
  by_cases h32 : x = 3 / 2
  · subst x; exact RunLow32.nonHigh_closed32 hS hIH ha hb hab hsum hz
  apply nonHigh_closed hS hIH _ ha hb hab hsum hz
  by_cases hs : IsSucc x
  · exact Or.inl hs
  · exact Or.inr (LimFacts.condC_below_thirteen_eighths hS.hx
      (lt_of_le_of_ne hS.hx.nonneg (Ne.symm h0)) hs hx h32 n)

private theorem ordered_bound (hUpper : HighUpper21) {x r a b : ℚ} {n : ℕ}
    (hS : Setting x n r) (hIH : IH (uOf x n r)) (hu : uOf x n r < 21 / 8)
    (ha : IsFusible a) (hb : IsFusible b) (hle : a ≤ b) (hab : |a - b| < 1)
    (hsum : a + b = sj x n + r) : hmax a ≤ hmax r ∧ hmax b ≤ hmax r := by
  have hx := base_lt hS hu
  by_cases hrl : ¬ IsSucc r ∨ r = x + 1 - 1 / 2 ^ (hmax x + n)
  swap
  · push Not at hrl
    exact succ_r_bound hS hIH hrl.1 hrl.2 ha hb hab hsum
  have hU : GapARange.Upper (uOf x n r) r := by
    intro A B hA hB hAB hvalid he
    have he' : A + B = sj x n + r := by
      rw [sj_c]; unfold uOf at he; linarith
    rcases lt_or_ge A (x + 2 * gapOf x) with hlow | hhigh
    · exact (nonHigh21 hS hIH hx hA hB hvalid he' hlow).2
    rw [sj_c] at he'
    have hh : High x n r A B :=
      ⟨hS.hx, hS.hn, hS.hr, hS.hrlo, hS.hrhi, hrl, hA, hB, he', hhigh, hAB, by linarith⟩
    by_cases hc : A = x + 4 * gapOf x - 1 / 2 ^ hmax r
    · exact (R2.gapA2_corner_closed hh hIH hc).elim
    by_cases hentry : EarlyEntry x r B
    · exact UpperRange.upper_frame01 hh hIH hentry
    · exact hUpper hh hIH hu hx hc hentry
  rcases lt_or_ge a (x + 2 * gapOf x) with hlow | hhigh
  · exact nonHigh21 hS hIH hx ha hb hab hsum hlow
  exact ⟨GapARange.high_split_lower_le hS (by linarith) hIH hU ha hb hle hab hsum hhigh,
    hU a b ha hb hle hab (by unfold uOf; rw [← sj_c, ← hsum])⟩

/-- Assemble the parent-height bound at an induction point below `21/8`. -/
theorem bound4 (hUpper : HighUpper21) {q : ℚ} (hq : q < 21 / 8) (hIH : IH q) : Bound4 q := by
  intro x y n hiv hr a b ha hb hab hsum
  obtain ⟨hS, he⟩ := setting_of_iniv hiv hr
  have hu : uOf x (n + 1) (partner x y q n) < 21 / 8 := by rwa [he]
  have hIH' : IH (uOf x (n + 1) (partner x y q n)) := by rwa [he]
  have hsplit := split_of_eq hiv hr hsum
  rcases le_total a b with h | h
  · exact ordered_bound hUpper hS hIH' hu ha hb h hab hsplit
  · rw [abs_sub_comm] at hab
    have hsplit' : b + a = sj x (n + 1) + partner x y q n := by rwa [add_comm b a]
    exact (ordered_bound hUpper hS hIH' hu hb ha h hab hsplit').symm

/-- Exact-window induction below `21/8`. The recursive calls need no bounds above it. -/
theorem good_below (hUpper : HighUpper21) {q : ℚ} (hq : IsFusible q) (hlt : q < 21 / 8) : Good q := by
  have key : ∀ s : {z : ℚ // IsFusible z}, s.1 < 21 / 8 → Good s.1 := by
    intro s
    refine wellFounded_lt.induction (C := fun t => t.1 < 21 / 8 → Good t.1) s ?_
    intro s ih hs
    have hIH : IH s.1 := fun v hv hvs => ih ⟨v, hv⟩ hvs (hvs.trans hs)
    exact good_of_bound s.2 hIH (bound4 hUpper hs hIH)
  exact key ⟨q, hq⟩ hlt

/-- Below `21/8`, the exact-window partner is fusible and has height one less. -/
theorem conj_below_21_8 (hUpper : HighUpper21) {x y q : ℚ} {n : ℕ}
    (hiv : InIv x y q n) (hq : IsFusible q) (hlt : q < 21 / 8) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  good_below hUpper hq hlt x y n hiv

end FusibleNumber.Assembly21
