module
public import CrossMany.Bias
@[expose] public section
noncomputable section
open EF Finset Real
namespace CrossMany.Suffix
variable {m a k d L : ℕ} {X : PointSet m} {E : Family m}
local notation "K" => (L:ℝ)
local notation "ω₀" => failure m d
local notation "c" => slope L m d
local notation "z" => level L m d k
local notation "Q" => raised L m d
local notation "β" => baseRate a m
namespace Params
variable (h : Params L m a d E)
include h

theorem base_small (small : (a:ℝ)/m ≤ 1/K^40) :
    β/Q ≤ 2/K^39 := by
  have k0 := h.kp
  have b : β ≤ 2*((a:ℝ)/m) := by
    rw [baseRate,← mul_div_assoc,div_le_div_iff₀ h.m1 h.mp]
    nlinarith [mul_le_mul_of_nonneg_left h.m2 (Nat.cast_nonneg a : (0:ℝ) ≤ a)]
  rw [div_le_iff₀ h.q0]
  apply b.trans
  apply le_trans (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 2))
  apply le_trans _ (mul_le_mul_of_nonneg_left h.q_min (by positivity : 0 ≤ 2/K^39))
  exact le_of_eq (by field_simp)

theorem slope_q : 2*Q/3 ≤ 1-c ∧ c ≤ 2*(1-Q) := by
  have k0 := h.kp
  have g : 3/K^2 ≤ 1/K/3 := by
    field_simp
    linarith [h.big]
  have u := h.q_bounds.2.2
  have f := mul_le_of_le_one_right (by positivity : 0 ≤ 3/K^2)
    (show 1-Q ≤ 1 by linarith [h.q0])
  constructor
  · linarith [h.q_min]
  exact u.trans (mul_le_mul_of_nonneg_right (by linarith [h.q_min,h.q1]) h.q_bounds.1.le)

theorem tilt_short (hx : X ∈ E) (ha : a < X.card) (l : Last L d a X k)
    (small : (a:ℝ)/m ≤ 1/K^40) :
    tilt β Q (k-1) (z-1) ≤ 1/K^36 := by
  have k0 := h.kp
  have k1 : 1 ≤ K := by linarith [h.big]
  have b0 := h.base0 hx ha l
  have b1 := sub_pos.mpr h.base1
  have q0 := h.q0
  have q1 := h.q_bounds.1
  obtain ⟨u,v⟩ := h.interior hx ha l
  have y : (1-c)*k ≤ (z:ℝ) := Nat.le_ceil _
  have y2 : (2:ℝ) ≤ z := by exact_mod_cast u
  have e : Q*k ≤ 3*((z:ℝ)-1) := by
    linarith [mul_le_mul_of_nonneg_right h.slope_q.1 (Nat.cast_nonneg k)]
  have f : ((k:ℝ)-z)*Q ≤ 6*((z:ℝ)-1)*(1-Q) := by
    calc
      _ ≤ (2*(1-Q)*k)*Q := by
        apply mul_le_mul_of_nonneg_right _ q0.le
        linarith [mul_le_mul_of_nonneg_right h.slope_q.2 (Nat.cast_nonneg k)]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right e q1.le]
  have p : ((1-β)/(1-Q))^(k-1-(z-1)) ≤ (exp 6)^(z-1) := by
    have t := div_pos b1 q1
    rw [← log_le_log_iff (pow_pos t _) (by positivity),log_pow,log_pow,log_exp,
      show k-1-(z-1) = k-z by omega,Nat.cast_sub v.le,Nat.cast_sub u.le,Nat.cast_one]
    have g : log ((1-β)/(1-Q)) ≤ Q/(1-Q) := by
      apply (log_le_sub_one_of_pos t).trans
      rw [div_sub_one q1.ne']
      exact div_le_div_of_nonneg_right (by linarith) q1.le
    apply le_trans (mul_le_mul_of_nonneg_left g
      (sub_nonneg.mpr (by exact_mod_cast v.le : (z:ℝ) ≤ k)))
    rw [← mul_div_assoc,div_le_iff₀ q1]
    linarith
  have s : β/Q*exp 6 ≤ 1/K^36 := by
    have exp6 : exp 6 ≤ 3^6 := by
      have u' := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 6
      rw [← exp_nat_mul] at u'
      norm_num at u' ⊢
      exact u'
    apply (mul_le_mul (h.base_small small) exp6 (exp_pos _).le (by positivity)).trans
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h.big (pow_pos k0 36).le,
      pow_le_pow_right₀ k1 (by decide : 37 ≤ 39),pow_pos k0 36]
  unfold tilt
  apply le_trans (mul_le_mul_of_nonneg_left p (pow_pos (div_pos b0 q0) (z-1)).le)
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) s _).trans
  simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ 1/K^36)
    ((div_le_one (by positivity)).mpr (one_le_pow₀ k1)) (by omega : 1 ≤ z-1)
end Params
end CrossMany.Suffix
