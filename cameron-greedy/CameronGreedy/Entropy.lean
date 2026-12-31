module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace CameronGreedy
open Real

noncomputable def entropy (t : ℝ) := log t + (t - 1) * log (t / (t - 1))

/-- Cross entropy of any Bernoulli model with odds u, scaled by t. -/
theorem cross_bound {t u : ℝ} (ht : 1 < t) (hu : 0 < u) :
    entropy t ≤ log u + t * log ((u+1)/u) := by
  have ht0 : 0 < t := by linarith
  have hv : 0 < t - 1 := by linarith
  have h := log_le_sub_one_of_pos (show 0 < t / (u + 1) by positivity)
  have k := log_le_sub_one_of_pos (show 0 < t * u / ((t-1)*(u+1)) by positivity)
  rw [log_div (by positivity) (by positivity)] at h
  rw [log_div (by positivity) (by positivity), log_mul ht0.ne' hu.ne',
    log_mul hv.ne' (by positivity)] at k
  have e : t/(u+1) - 1 + (t-1)*(t*u/((t-1)*(u+1))-1) = 0 := by
    field_simp
    ring
  unfold entropy
  rw [log_div ht0.ne' hv.ne', log_div (by positivity) hu.ne']
  linarith only [e, h, mul_le_mul_of_nonneg_left k hv.le]

theorem entropy_lower {t : ℝ} (ht : 2 < t) : 2 * log 2 < entropy t := by
  have hp : 0 < t - 1 := by linarith
  have h := cross_bound (t := 2) (by norm_num) hp
  norm_num [entropy] at h
  have k := log_pos (show 1 < t / (t-1) from (one_lt_div hp).2 (by linarith))
  unfold entropy
  rw [log_div (by linarith : t ≠ 0) hp.ne'] at k ⊢
  rw [log_div (by linarith : t ≠ 0) hp.ne'] at h
  linarith only [h, mul_pos (sub_pos.mpr ht) k]

theorem case_two_drop {t s : ℝ} (ht : 2 < t) (hs : 0 < s) :
    entropy t / 2 < log s + t * log (1 + 1 / (2*s)) := by
  have h := cross_bound (t := t) (by linarith) (show 0 < 2*s by positivity)
  rw [log_mul (by norm_num) hs.ne', add_div, div_self (by positivity : 2*s ≠ 0)] at h
  linarith only [h, entropy_lower ht]

end CameronGreedy
