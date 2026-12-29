module

public import Myers.LargePeak
public import Myers.LargeCenter
public import Myers.ScalarTail

@[expose] public section

/-! The slope and area bounds in original units. -/
namespace Myers.K7
open Rect

theorem mul_slope_le_mu (o : Bool) (s h m : ℕ) (hs : 1 ≤ s) (hm : 2*m ≤ h)
    (hm' : h ≤ 2*m+1) (x : ℚ) :
    x * slope o s h x ≤ mu s m * R (2*s+o.toNat) h := by
  obtain ⟨i,hi⟩ := step_exists s h x
  rw [slope_step o s h hi,Q]
  split
  next e =>
    refine le_trans ?_ (peak_le_mu o s h m i (h-i) hs hm hm' (by omega))
    exact mul_le_mul_of_nonneg_right (hi.2.2 _ le_rfl e).le (Nat.cast_nonneg _)
  next =>
    rw [Nat.cast_zero,mul_zero]
    exact mul_nonneg (mu_pos _ _).le (Nat.cast_nonneg _)

theorem omega_le_mu (o : Bool) (s h m : ℕ) (hs : 1 ≤ s) (hm : 2*m ≤ h)
    (hm' : h ≤ 2*m+1) :
    (R s m : ℚ) * R (s+o.toNat) m ≤ mu s m * R (2*s+o.toNat) h := by
  refine le_trans ?_ (peak_le_mu o s h m m (h-m) hs hm hm' (by omega))
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast R_mono (s+o.toNat) (show m ≤ h-m by omega) :
      (R (s+o.toNat) m : ℚ) ≤ R (s+o.toNat) (h-m)) (Nat.cast_nonneg _)

end Myers.K7
