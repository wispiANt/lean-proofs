module
public import Multipartite.Parameters
@[expose] public section
namespace Gap.Construction
open Real
theorem two_exp : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]

theorem twopow (m : ℕ) : (2 : ℝ)^m ≤ exp m := by
  simpa [← exp_nat_mul] using pow_le_pow_left₀ (by norm_num) two_exp m

theorem population {m P d : ℕ} (hm : 0 < m) (hp : P ≤ 2*m) (hd : 1 ≤ d) :
    2 * 2^P * ((d^(3*m) : ℕ) : ℝ) ≤ exp (10*d*m) := by
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : (P:ℝ) ≤ 2*m := by exact_mod_cast hp
  have h₃ : (1:ℝ) ≤ d := by exact_mod_cast hd
  push_cast
  apply le_trans (mul_le_mul (mul_le_mul two_exp (twopow P) (by positivity) (by positivity))
    (pow_le_pow_left₀ (Nat.cast_nonneg d) (show (d:ℝ) ≤ exp d by linarith [add_one_le_exp d])
      (3*m)) (by positivity) (by positivity))
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  push_cast
  nlinarith

theorem avoidance {m P d : ℕ} (hm : 0 < m) (hp : P ≤ 2*m) (hd : 2 ≤ d) :
    1 < ((d^(3*m) : ℕ) : ℝ) * ((d:ℝ)⁻¹)^P := by
  have h : 1 < (d:ℝ) := by exact_mod_cast hd
  rw [inv_pow, ← div_eq_mul_inv, one_lt_div (by positivity)]
  push_cast
  exact pow_lt_pow_right₀ h (by omega)

theorem sparse_rate {m P Q L : ℕ} {C Z : ℝ} (hm : 0 < m) (hp : P ≤ 2*m)
    (hQ : 0 < Q) (hL : L = 4*(Q*Q)) (hC : 1 ≤ C) (hZ : Z ≤ exp (C*m)) (hZ' : 0 ≤ Z) :
    (2:ℝ)^(P*(Q*Q)) * (Z * exp (-(2*C)*m))^L < 1 := by
  apply lt_of_le_of_lt (mul_le_mul (twopow _) (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hZ (exp_pos (-(2*C)*m)).le) L) (by positivity) (by positivity))
  rw [← exp_add, ← exp_nat_mul, ← exp_add, exp_lt_one_iff,hL]
  push_cast
  have h₁ : (P:ℝ) ≤ 2*m := by exact_mod_cast hp
  have h₂ : (P:ℝ) < 4*C*m := by nlinarith [show (0:ℝ) < m by positivity]
  nlinarith [mul_lt_mul_of_pos_right h₂ (show (0:ℝ) < Q* (Q:ℝ) by positivity)]

theorem combined_rate {C M H B Z : ℝ} (hm : 0 < M) (hc : 1 ≤ C) (hb : B ≤ M)
    (hz : Z ≤ exp (C*M)) (h : 4*C*M ≤ H) :
    Z * exp B * exp (-H) < 1 := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hz (exp_pos B).le) (exp_pos (-H)).le)
  rw [← exp_add, ← exp_add, exp_lt_one_iff]
  nlinarith

theorem decay {C M Z : ℝ} {B : ℕ} (hm : 0 < M) (hc : 1 ≤ C) (hb : (B:ℝ) ≤ M)
    (hz : Z ≤ exp (C*M)) (hz' : 0 ≤ Z) :
    Z^2 * 2^B * exp (-(6*C*M)) < 1 := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ hz' hz 2) (twopow B) (by positivity) (by positivity))
    (exp_pos (-(6*C*M))).le)
  rw [sq, ← exp_add, ← exp_add, ← exp_add, exp_lt_one_iff]
  nlinarith

theorem estimate {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : z ≤ y) :
    x / y * z ≤ x := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hy]
  exact mul_le_mul_of_nonneg_left hz hx

theorem dirs_rate {P m Q : ℕ} {e v C : ℝ} (hc : 1 ≤ C) (hm : 0 < m)
    (hp : P ≤ 2*m) (hv : v*e = 64*C) (hq : exp v ≤ ((Q-1 : ℕ):ℝ)) :
    2 * exp ((P : ℝ) / (Q-1 : ℕ) * (exp v - 1) - v*(e*m/4)) < 1 := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right two_exp (exp_pos _).le)
  rw [← exp_add, exp_lt_one_iff]
  have h := estimate (Nat.cast_nonneg P) ((exp_pos v).trans_le hq) (by linarith : exp v-1 ≤ ((Q-1 : ℕ):ℝ))
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : (P:ℝ) ≤ 2*m := by exact_mod_cast hp
  nlinarith [congrArg (fun y : ℝ => y*m) hv]

theorem rare_rate {m Q : ℕ} {e v C : ℝ} (hc : 1 ≤ C)
    (hv : v*e = 64*C) (hq : exp v ≤ (Q:ℝ)) :
    exp ((2*m : ℝ) / Q * (exp v - 1) - v*(e*m/2)) ≤ exp (-(2*C)*m) := by
  apply exp_le_exp.mpr
  have h := estimate (by positivity : (0:ℝ) ≤ 2*m) ((exp_pos v).trans_le hq) (by linarith : exp v-1 ≤ (Q:ℝ))
  nlinarith [congrArg (fun y : ℝ => y*m) hv, Nat.cast_nonneg (α := ℝ) m]

theorem hash_cost {a B D : ℕ} {v : ℝ} (hb : 0 < B) (hd : (a:ℝ)*D = B)
    (hv : 4*exp v ≤ D) :
    (4*a / (B : ℝ)) * (exp v-1) ≤ 1 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) a)]

theorem losses {e v C m Q s c z : ℝ} (he : 0 < e) (he' : e ≤ 1/100) (hc : 1 ≤ C)
    (hm : 0 < m) (hq : 1 ≤ Q) (hv : v*e = 64*C) (hz : z ≤ 1)
    (hs : s = 3*e*m/4) (hcut : c = e*m/2) :
    m*Q*z - v*(e*m*Q) ≤ -(6*C*m) ∧ s*z - v*(s-c) ≤ -(6*C*m) := by
  have hm' : m ≤ C*m := by nlinarith
  have h₁ : 0 < m*Q := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_right hz h₁.le
  have h₃ := mul_le_mul_of_nonneg_right hq (show 0 ≤ C*m by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hc h₁.le
  have h₅ := mul_le_mul_of_nonneg_right hz (show 0 ≤ s by rw [hs]; positivity)
  constructor
  · nlinarith only [h₂,h₃,h₄,congrArg (fun y : ℝ => y*m*Q) hv, h₁]
  · rw [hs,hcut]
    nlinarith [congrArg (fun y : ℝ => y*m) hv]

theorem final_rates {a B : ℕ} {C M Z e T t Q D : ℝ}
    (hm : 0 < M) (hc : 1 ≤ C) (hb : (B:ℝ) ≤ M)
    (hz : Z ≤ exp (C*M)) (hz' : 0 ≤ Z) (he : 0 < e) (he' : e ≤ 1/100)
    (hd : 0 < D) (hq : 32*C*D ≤ e^3*Q) (hT : 0 < T)
    (ha : M*Q/D ≤ a*T) (ht : T/2 ≤ t)
    (hf : (T+1)*exp (-(e^2*(e*T/2))/2) ≤ exp (-(e^3*T)/8)) :
    Z * 2^B * exp (-(e^2*(t*a))/2) < 1 ∧
    Z * 2^B * ((T+1)*exp (-(e^2*(e*T/2))/2))^a < 1 := by
  have hh : 4*C*M ≤ (a:ℝ)*(e^3*T)/8 := by
    have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ e^3 by positivity)
    rw [← mul_div_assoc,div_le_iff₀ hd] at h₁
    apply le_of_mul_le_mul_right _ hd
    nlinarith only [h₁,mul_le_mul_of_nonneg_right hq hm.le]
  have ht' : 4*C*M ≤ e^2*(t*a)/2 := by
    have h₁ : e^3 ≤ 2*e^2 := by nlinarith [mul_le_mul_of_nonneg_right he' (sq_nonneg e)]
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ T*a by positivity)
    have h₃ := mul_le_mul_of_nonneg_right ht (show 0 ≤ e^2*a by positivity)
    nlinarith only [hh,h₂,h₃]
  have hZ := mul_le_mul_of_nonneg_left (twopow B) hz'
  constructor
  · rw [neg_div]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hZ (exp_pos _).le) (combined_rate hm hc hb hz ht')
  · apply lt_of_le_of_lt (mul_le_mul hZ (pow_le_pow_left₀ (by positivity) hf a)
      (by positivity) (by positivity))
    rw [← exp_nat_mul,neg_div,mul_neg,← mul_div_assoc]
    exact combined_rate hm hc hb hz hh
end Gap.Construction
