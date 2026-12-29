module

public import Myers.WordGreedy
public import Myers.Kernel

@[expose] public section

/-! The arithmetic quantities of the word search in the notation of
the mixed sums. -/
namespace Myers.Payment
open Finset Word

theorem credit_sum (h t x : ℕ) :
    credit h (t+2) x = ∑ i ∈ range (t+1), weight h (i+2) * (R 2 i - x) := by
  induction t with
  | zero =>
    simp [credit, term, R, w_choose]
  | succ t ih =>
    rw [sum_range_succ, credit, ih, term]
    simp [R, w_choose]

theorem target_sum (h t : ℕ) :
    target h (t+2) = 4 * ∑ i ∈ range (t+1), weight h (i+2) * R 3 i := by
  induction t with
  | zero => simp [target, R, w_choose]
  | succ t ih =>
    rw [sum_range_succ, target, ih]
    simp [R, w_choose, mul_assoc, mul_add]

theorem weighted_sum (h : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (h+1), weight h (i+2) * f i) = P^[3] f h := by
  rw [Pit_eq_sum, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [weight, w_choose, show h+1-1-i = h-i by omega, show h+4-(h-i+2) = i+2 by omega]

theorem credit_eq (h x : ℕ) : credit h (h+2) x = Hodd 2 x 0 h := by
  rw [credit_sum, weighted_sum h (fun i => R 2 i - x)]
  simp [Hodd]

theorem target_eq (h : ℕ) : target h (h+2) = 4 * w 7 h := by
  rw [target_sum, weighted_sum]
  change 4 * P^[3] (w 4) h = _
  rw [Pit_w]

end Myers.Payment
