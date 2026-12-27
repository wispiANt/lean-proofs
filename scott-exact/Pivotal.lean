module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Section 2. Work with the probability mass already multiplied into
the correction, avoiding singular denominators at the endpoints. -/
noncomputable section
namespace ExactSplit

def sign (v : ℝ) : ℝ := if 0 ≤ v then 1 else -1

theorem test (v s f : ℝ) (hf : f = 1 ∨ f = -1) :
    v * (f - s) ≤ v * (sign v - s) := by
  unfold sign
  split <;> rcases hf with rfl | rfl <;> linarith

theorem favorable {r : ℕ} (hr : 4 ≤ r) (v s : ℝ) (hs : s = 1 ∨ s = -1) :
    (3 - (r : ℝ)) * (v * (sign v - s)) ≤ 0 := by
  have h : (4 : ℝ) ≤ r := by exact_mod_cast hr
  apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
  simpa using test v s s hs

/-- Two-point version of the pivotal inequality. The right side is the
derivative in the i-th mean of E[(U-tV)(F-s)] plus the i-th correction.
The factor 1/2 is common to both sides. -/
theorem pivotal {g a b c d t : ℝ} (s : ℝ) (ht : -1 ≤ t) (ht' : t ≤ 1)
    (hm : d ≤ c) (hp : g ≤ a + |c|) (hn : g ≤ b + |d|) :
    g * (sign c - sign d) ≤
      (a - t*c) * (sign c - s) - (b - t*d) * (sign d - s) +
      (1+t) * ((c-d)/2 - (a-b)/2) * (sign c - s) +
      (1-t) * (-(c-d)/2 - (a-b)/2) * (sign d - s) := by
  have h : g * (sign c - sign d) ≤
      ((1-t)/2*(a+c) + (1+t)/2*(b-d)) * (sign c - sign d) := by
    unfold sign
    by_cases hc : 0 ≤ c
    · rw [ite_eq_left hc]
      by_cases hd : 0 ≤ d
      · simp [hd]
      rw [ite_eq_right hd]
      rw [abs_of_nonneg hc] at hp
      rw [abs_of_neg (lt_of_not_ge hd)] at hn
      linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht'),
        mul_le_mul_of_nonneg_left hn (show 0 ≤ 1+t by linarith)]
    · simp [hc, show ¬ 0 ≤ d from fun h => hc (h.trans hm)]
  exact h.trans_eq (by ring)

end ExactSplit
