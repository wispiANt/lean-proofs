module

public import Brace.Definitions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Scalar estimates after the two pair-intersection cases. -/
open EF
namespace Brace
variable {r n : ℕ} {p x m : ℝ}

theorem strong_estimate (hp : 0 < p) (hu : p ≤ 1/2) (r : ℕ) :
    (p / (1/2)) ^ r * value r (1/2) ≤ value r p := by
  unfold value
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ (by norm_num : (1:ℝ)/2 ≠ 0)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.le _)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg r)) _

theorem tight_estimate (hr : 3 ≤ r) (hl : 1/(r:ℝ) ≤ p) (hu : p ≤ 1/2)
    (hm : m / p^(r-1) ≤ 1 + (odds p - odds p ^ 2)*x +
      ((r-2:ℕ):ℝ)*odds p*min x (p^2)) : m ≤ value r p := by
  have hp : 0 < p := lt_of_lt_of_le (by positivity) hl
  have hr' : 0 < (r : ℝ) := by positivity
  have hlo : 1 ≤ odds p := by
    rw [odds,le_div_iff₀ hp]
    linarith
  have hhi : odds p ≤ r - 1 := by
    rw [odds,div_le_iff₀ hp]
    rw [div_le_iff₀ hr'] at hl
    linarith
  have hneg : odds p - odds p ^ 2 ≤ 0 := by nlinarith
  have hpos : 0 ≤ odds p * (r - 1 - odds p) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hhi)
  rw [Nat.cast_sub (show 2 ≤ r by omega),Nat.cast_ofNat] at hm
  have h : m / p^(r-1) ≤ p * (r + 1 - r*p) := by
    calc
      _ ≤ _ := hm
      _ ≤ 1 + (odds p - odds p ^ 2)*min x (p^2) + (r-2:ℝ)*odds p*min x (p^2) :=
        add_le_add_left (add_le_add_right
          (mul_le_mul_of_nonpos_left (min_le_left _ _) hneg) _) _
      _ = 1 + odds p * (r - 1 - odds p) * min x (p^2) := by ring
      _ ≤ 1 + odds p * (r - 1 - odds p) * p^2 :=
        add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hpos) _
      _ = _ := by unfold odds; field_simp; ring
  apply (div_le_iff₀ (pow_pos hp _)).mp h |>.trans
  rw [value,show p^r = p^(r-1)*p by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]]
  exact le_of_eq (by ring)

end Brace
