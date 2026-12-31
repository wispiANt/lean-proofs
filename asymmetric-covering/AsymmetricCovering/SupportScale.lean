module
public import AsymmetricCovering.SupportLabels
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Take q = t^R. A constant slack in M is sufficient for each fixed
upper bound strictly above the desired leading constant. -/
@[expose] public section
namespace AsymmetricCovering.Liu
noncomputable section

theorem overlap_scale {M R : ℕ} {a t : ℝ} (hr : 0 < R) (ht : 0 < t)
    (_ha : 0 < a) (hm : (M : ℝ) ≤ a * (t^R * t)) :
    (R : ℝ) * ((M-1).choose (R-1) : ℝ) / (t^R)^R ≤ R * a^(R-1) / t := by
  have h : ((M-1).choose (R-1) : ℝ) ≤ (a * (t^R * t))^(R-1) := by
    apply le_trans (b := (M:ℝ)^(R-1))
    · exact_mod_cast (Nat.choose_le_pow (M-1) (R-1)).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    gcongr
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg R))
    (by positivity))
  have he : (t^R * t)^(R-1) * t = (t^R)^R := by
    apply mul_right_cancel₀ (show t^R ≠ 0 by positivity)
    rw [mul_assoc,mul_comm t,← pow_succ,Nat.sub_add_cancel hr,mul_pow]
  rw [mul_pow,div_le_div_iff₀ (by positivity) ht]
  exact le_of_eq (by rw [mul_assoc,mul_assoc,he,mul_assoc])

theorem choose_scale {M R : ℕ} {a t : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hm : a * (t^R * t) + R ≤ (M : ℝ)) :
    (a^R / R.factorial) * t^R ≤ (M.choose R : ℝ) / (t^R)^R := by
  have hM : R ≤ M+1 := by
    have hh : (R:ℝ) ≤ M := by linarith [show 0 ≤ a * (t^R * t) by positivity]
    exact Nat.le_succ_of_le (by exact_mod_cast hh)
  have hc : a * (t^R * t) ≤ ((M+1-R : ℕ) : ℝ) := by
    rw [Nat.cast_sub hM,Nat.cast_add,Nat.cast_one]
    linarith
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (Nat.pow_le_choose R M)
  calc
    _ = (a * (t^R * t))^R / R.factorial := by rw [mul_pow,mul_pow]; ring
    _ ≤ _ := by gcongr

theorem scale_mean {M R t : ℕ} {a A ε : ℝ} (hr : 0 < R) (ht : 0 < t)
    (ha : 0 < a) (hA : 0 < A) (hε : 0 < ε)
    (hm : a * ((t:ℝ)^R * t) + R ≤ (M : ℝ)) (hM : (M:ℝ) ≤ A * ((t:ℝ)^R * t))
    (hs : 1+ε ≤ a^R / R.factorial * (1 - R * A^(R-1) / t)) :
    ((t^R:ℕ):ℝ) + ε * (t:ℝ)^R ≤ meanBound M R ((t^R)^R) := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have h1 := choose_scale ht' ha hm
  have h2 := overlap_scale hr ht' hA hM
  have hp : 0 ≤ 1 - (R:ℝ) * A^(R-1) / t := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg (show 0 < a^R / (R.factorial:ℝ) by positivity) h]
  unfold meanBound
  push_cast
  calc
    _ = (1+ε) * (t:ℝ)^R := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ (t:ℝ)^R)).trans
      rw [mul_right_comm]
      exact mul_le_mul h1 (sub_le_sub_left h2 _) hp (by positivity)

end
end AsymmetricCovering.Liu
