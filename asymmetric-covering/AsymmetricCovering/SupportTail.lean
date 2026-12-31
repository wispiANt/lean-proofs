module
public import AsymmetricCovering.SupportScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential concentration at q = t^R, R ≥ 2. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Filter Real Topology
noncomputable section

theorem below_exp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)^n * exp (-(c*t)) < 1 := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
  filter_upwards [h.eventually_lt_const (pow_pos hc n)] with t ht
  change (c * (t:ℝ))^n * exp (-(c*t)) < c^n at ht
  rw [mul_pow,mul_assoc] at ht
  apply lt_of_mul_lt_mul_left _ (pow_pos hc n).le
  rwa [mul_one]

theorem scale_tail {R M t : ℕ} {A d ε : ℝ} (hr : 2 ≤ R) (ht : 1 ≤ (t:ℝ))
    (hA : 0 < A) (hd : 0 < d) (he : ε = 2*A*d)
    (hm : (M:ℝ) ≤ A * ((t:ℝ)^R * t))
    (hp : (t:ℝ)^(R*R) * exp (-(A*d^2*t)) < 1) :
    (((t^R)^R:ℕ):ℝ) * exp (M*(d/t)^2 - (d/t)*(ε*(t:ℝ)^R)) < 1 := by
  have ht0 : (0:ℝ) < t := by linarith
  push_cast
  rw [← pow_mul]
  apply lt_of_le_of_lt _ hp
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  calc
    _ ≤ A * ((t:ℝ)^R * t)*(d/t)^2 - (d/t)*(ε*(t:ℝ)^R) :=
      sub_le_sub (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) le_rfl
    _ = -(A*d^2 * ((t:ℝ)^R/t)) := by rw [he]; field_simp; ring
    _ ≤ _ := by
      apply neg_le_neg
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ ht0,← sq]
      exact pow_le_pow_right₀ ht hr

theorem slack_mean {R : ℕ} {a A ε : ℝ} (h : 1 + ε < a^R / R.factorial) :
    ∀ᶠ t : ℕ in atTop, 1 + ε ≤ a^R / R.factorial * (1 - R * A^(R-1) / t) := by
  have hz := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
    ((R:ℝ) * A^(R-1))
  have hm := ((tendsto_const_nhds (x := (1:ℝ))).sub hz).const_mul (a^R / R.factorial)
  have hs := hm.eventually_const_lt (show 1 + ε < a^R / R.factorial * (1 - R * A^(R-1)*0)
    by simpa using h)
  filter_upwards [hs] with t ht
  simpa only [div_eq_mul_inv,Function.comp_apply] using ht.le

end
end AsymmetricCovering.Liu
