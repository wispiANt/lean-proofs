module

public import Joined.WindowRepairs.GoodPools
public import Joined.WindowRepairs.WindowConstants

@[expose] public section

/-! 18.6, steps 3 and 4: the constants, and Cauchy-Schwarz. -/

namespace WindowRepairs

open Finset Filter Window WindowHomogeneous
open scoped BigOperators Topology

/-- Cauchy-Schwarz on the pools of an event. -/
theorem rowAvg_event_sq {N l : ℕ} {P : Row N} (p : Row N → ℝ) (E : Row N → Prop) :
    (rowAvg l P fun U => p U*ind (E U))^2 ≤
      rowAvg l P (fun U => (p U)^2)*rowAvg l P (fun U => ind (E U)) := by
  rw [rowAvg_eq,rowAvg_eq,rowAvg_eq,div_pow,div_mul_div_comm,← pow_two]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have h := sum_mul_sq_le_sq_mul_sq (P.powersetCard l) p fun U => ind (E U)
  refine h.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun U _ => ?_
  by_cases hU : E U
  · rw [ind_true hU]; norm_num
  · rw [ind_false hU]; norm_num

/-- With `w = b/(8m)`, `m = k+2`: the ratio of the lower to the upper window products. -/
theorem slot_ratio {k : ℕ} {τ w M : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1) (hτ : 0 ≤ τ)
    (hM : 4*M^2*(k+2:ℕ) ≤ 1) (hτ₁ : 1280*τ*(k+2:ℕ) ≤ w) :
    w/6 ≤ Kl (1/(16*(k+2:ℕ))) τ w M ∧ Kl (1/(16*(k+2:ℕ))) τ w M ≤ 1 ∧
      (w/24)^2*((Kp (1/(16*(k+2:ℕ))) τ w)^k*√(k+1))^2 ≤
        (k+2:ℕ)*((Kl (1/(16*(k+2:ℕ))) τ w M)^(k+1))^2 := by
  obtain ⟨hφ,hφ₁⟩ := phi_bounds
  set m : ℝ := ((k+2:ℕ):ℝ) with hm
  have hmk : m = k+2 := by rw [hm]; push_cast; ring
  have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hm₂ : 2 ≤ m := by linarith
  have hm₀ : 0 < m := by linarith
  set φ := LastTools.phi 0
  set x : ℝ := 1/(16*m) with hx
  have hx₀ : 0 < x := by positivity
  have hxm : 16*x*m = 1 := by rw [hx]; field_simp
  have hx₁ : x ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hM' : 2*M^2 ≤ 8*x := by nlinarith
  have hwφ : w/3 ≤ w*φ := by nlinarith
  have hτ' : 80*τ ≤ 3*x*(w*φ) := by
    have h₁ : 80*τ ≤ x*w := by nlinarith
    have : x*w ≤ 3*x*(w*φ) := by nlinarith [mul_le_mul_of_nonneg_left hwφ hx₀.le]
    linarith
  have hwφ₀ : 0 < w*φ := by nlinarith
  have hlow : w*φ*(1-12*x) ≤ Kl x τ w M := by
    unfold Kl
    have h₁ : 1-9*x ≤ (1-x)*(1-2*M^2) := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ hwφ₀.le
    change _ ≤ w*φ*(1-x)*(1-2*M^2)-80*τ
    linarith
  have hup : Kp x τ w ≤ w*φ*(1+5*x) := by
    unfold Kp; change w*φ*(1+2*x)+80*τ ≤ _; linarith
  have hKp : 0 ≤ Kp x τ w := Kp_nonneg hτ hw.le hx₀.le
  have hKl : w/6 ≤ Kl x τ w M := by nlinarith
  have hKl₁ : Kl x τ w M ≤ 1 := by
    unfold Kl; change w*φ*(1-x)*(1-2*M^2)-80*τ ≤ 1
    have h₁ : (1-x)*(1-2*M^2) ≤ 1 := by nlinarith [sq_nonneg M]
    have h₂ : w*φ ≤ 1 := by nlinarith
    nlinarith
  -- the products
  have hP : (1:ℝ)/4 ≤ (1-12*x)^(k+1) := by
    have h₁ := one_add_mul_le_pow (a := -(12*x)) (by linarith) (k+1)
    have h₂ : ((k+1:ℕ):ℝ)*(-(12*x)) = -(12*x)*(k+1) := by push_cast; ring
    rw [h₂] at h₁
    have h₃ : 12*x*(k+1) ≤ 3/4 := by nlinarith
    calc
      (1:ℝ)/4 ≤ 1+-(12*x)*(k+1) := by linarith
      _ ≤ (1+-(12*x))^(k+1) := h₁
      _ = _ := by ring
  have hQ : (1+5*x)^k ≤ 2 := by
    have h₁ : (1+5*x)^k ≤ Real.exp (5*x*k) := by
      rw [mul_comm (5*x) (k:ℝ),Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (5*x)]) k
    have h₂ : 5*x*k ≤ 1/2 := by nlinarith
    refine h₁.trans ((Real.exp_le_exp.mpr h₂).trans ?_)
    have h₃ := Real.exp_one_lt_d9
    have h₄ : Real.exp (1/2)^2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1/2)]
  have hkey : w/12*(Kp x τ w)^k*(1/2) ≤ (Kl x τ w M)^(k+1) := by
    have h₁ : (w*φ*(1-12*x))^(k+1) ≤ (Kl x τ w M)^(k+1) :=
      pow_le_pow_left₀ (by nlinarith) hlow _
    have h₂ : (Kp x τ w)^k ≤ (w*φ*(1+5*x))^k := pow_le_pow_left₀ hKp hup k
    have h₃ : 0 < (w*φ)^k := by positivity
    calc
      _ ≤ w/12*(w*φ*(1+5*x))^k*(1/2) := by gcongr
      _ = w/12*(w*φ)^k*(1/2)*(1+5*x)^k := by rw [mul_pow]; ring
      _ ≤ w/12*(w*φ)^k*(1/2)*2 := by gcongr
      _ = w/3*(w*φ)^k*(1/4) := by ring
      _ ≤ w*φ*(w*φ)^k*(1-12*x)^(k+1) := by gcongr
      _ = (w*φ*(1-12*x))^(k+1) := by rw [mul_pow (w*φ),pow_succ (w*φ)]; ring
      _ ≤ _ := h₁
  have hs : √((k:ℝ)+1)^2 = k+1 := Real.sq_sqrt (by positivity)
  have hKk : 0 ≤ (Kp x τ w)^k := pow_nonneg hKp k
  refine ⟨hKl,hKl₁,?_⟩
  calc
    _ = (w/12*(Kp x τ w)^k*(1/2))^2*√((k:ℝ)+1)^2 := by ring
    _ ≤ ((Kl x τ w M)^(k+1))^2*√((k:ℝ)+1)^2 := by gcongr
    _ = (k+1)*((Kl x τ w M)^(k+1))^2 := by rw [hs]; ring
    _ ≤ m*((Kl x τ w M)^(k+1))^2 := by gcongr; linarith

end WindowRepairs
