module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CrossUniform.Orders

/-- Cleared form of the ratio hypothesis, automatic at the endpoints.
Here w is the weight just before rank l and d is its increment. -/
def Ratio (m h l w d : ℚ) : Prop := l * (m-h-l) * d ≤ m*h*w

theorem automatic {m h l w d : ℚ} (hm : 0 < m) (hh : 0 < h)
    (hw : 0 < w) (hd : 0 < d) (hl : 0 ≤ l) (he : l = 0 ∨ m-h ≤ l) :
    Ratio m h l w d := by
  have hx : l * (m-h-l) ≤ 0 := by
    rcases he with hz | hu
    · simp [hz]
    · exact mul_nonpos_of_nonneg_of_nonpos hl (by linarith)
  exact (mul_nonpos_of_nonpos_of_nonneg hx hd.le).trans (mul_pos (mul_pos hm hh) hw).le

/-- The conditional slot bound and the necessary equality conditions.
The two sides are cross-multiplied, so the same inequality can be summed over orders. -/
theorem slot {m h a l w d : ℚ} (hm : 0 < m) (hh : 0 < h)
    (ha : 0 < a) (ha' : a+h < m) (hl : l ≤ m)
    (hw : 0 < w) (hd : 0 < d) (hr : Ratio m h l w d) :
    m * (a*w + min a l*d) ≤ (a+h) * (m*w + l*d) ∧
    (m * (a*w + min a l*d) = (a+h) * (m*w + l*d) →
      l = a ∧ a * (m-h-a) * d = m*h*w) := by
  unfold Ratio at hr
  have hp := mul_pos (mul_pos hm hh) hw
  rcases le_or_gt l 0 with hz | hp'
  · rw [min_eq_right (by linarith : l ≤ a)]
    have hn := mul_nonpos_of_nonpos_of_nonneg hz hd.le
    have hs := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ m-a-h) hn
    constructor
    · linarith
    · intro ht
      constructor <;> linarith
  rcases le_or_gt m l with he | he
  · have eq := le_antisymm hl he
    subst l
    rw [min_eq_left (by linarith : a ≤ m)]
    have hs := mul_pos (mul_pos hm hh) hd
    constructor
    · linarith
    · intro ht
      constructor <;> linarith
  rcases lt_trichotomy l a with e | e | e
  · rw [min_eq_right e.le]
    have hs := mul_pos (mul_pos hp' (sub_pos.mpr e)) hd
    constructor
    · linarith
    · intro ht
      constructor <;> linarith
  · subst l
    rw [min_self]
    constructor
    · linarith
    · intro ht
      constructor <;> linarith
  · rw [min_eq_left e.le]
    have hs := mul_pos (mul_pos (sub_pos.mpr e) (sub_pos.mpr he)) hd
    constructor
    · linarith
    · intro ht
      constructor <;> linarith

/-- Log-convexity survives addition of the one-step translate. -/
theorem child_logConvex {a b c d : ℚ} (hb : 0 < b) (hc : 0 < c)
    (h₁ : b*b ≤ a*c) (h₂ : c*c ≤ b*d) :
    (b+c)*(b+c) ≤ (a+b)*(c+d) := by
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left ((mul_self_nonneg b).trans h₁) hc
  have h₃ : b*c ≤ a*d := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [mul_le_mul_of_nonneg_right h₁ hc.le, mul_le_mul_of_nonneg_left h₂ ha]
  linarith

/-- Slack in a parent ratio. -/
def gap (m h j w d : ℚ) := m*h*w - j*(m-h-j)*d

/-- Keep the factor m in the child weights. The slack decomposes exactly
into two parent slacks, so strictness propagates from either one. -/
theorem child_gap (m h j w d e : ℚ) :
    gap (m-1) h j (m*w-(m-j)*d) ((j+1)*e+(m-j)*d) =
      (m-1-j)*gap m h j (w-d) d + j*gap m h (j+1) w e := by
  unfold gap
  ring

theorem child_ratio {m h j w d e : ℚ} (hj : 0 < j) (hj' : j < m-1)
    (hd : Ratio m h j (w-d) d) (he : Ratio m h (j+1) w e) :
    Ratio (m-1) h j (m*w-(m-j)*d) ((j+1)*e+(m-j)*d) ∧
    (gap (m-1) h j (m*w-(m-j)*d) ((j+1)*e+(m-j)*d) = 0 →
      gap m h j (w-d) d = 0 ∧ gap m h (j+1) w e = 0) := by
  have h₁ : 0 ≤ gap m h j (w-d) d := sub_nonneg.mpr hd
  have h₂ : 0 ≤ gap m h (j+1) w e := sub_nonneg.mpr he
  have h₃ := sub_pos.mpr hj'
  have p := mul_nonneg h₃.le h₁
  have q := mul_nonneg hj.le h₂
  constructor
  · apply sub_nonneg.mp
    change 0 ≤ gap _ _ _ _ _
    rw [child_gap]
    exact add_nonneg p q
  · rw [child_gap]
    intro hh
    constructor
    · exact (mul_eq_zero.mp (show (m-1-j)*gap m h j (w-d) d = 0 by linarith)).resolve_left h₃.ne'
    · exact (mul_eq_zero.mp (show j*gap m h (j+1) w e = 0 by linarith)).resolve_left hj.ne'

/-- Adjacent truncation tails are ordered, in cross-multiplied form. -/
theorem tails {a b c : ℚ} (h : b*b ≤ a*c) :
    b*(a+b) ≤ a*(b+c) := by linarith

/-- Interpolation for unequal section ranks. Here x and y are the two
pieces (m-j) ΔW_j and (j+1) ΔW_{j+1} of the child increment. -/
theorem interpolate (m w x y : ℚ) :
    y*(m*w-x) + x*(m*w+y) = (x+y)*(m*w) := by ring

end CrossUniform.Orders
