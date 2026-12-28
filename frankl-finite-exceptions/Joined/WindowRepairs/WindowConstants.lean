module

public import Joined.WindowRepairs.Chain

@[expose] public section

/-! The products of the one-row masses for `β₁ = 1/(16m)` and small `τ`. -/

namespace WindowRepairs

open Finset Window WindowHomogeneous
open scoped BigOperators

theorem phi_bounds : 1/3 ≤ LastTools.phi 0 ∧ LastTools.phi 0 ≤ 1/2 := by
  have h : LastTools.phi 0 = 1/√(2*Real.pi) := by unfold LastTools.phi; simp
  have h₁ : √(2*Real.pi) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_four]
  have h₂ : 2 ≤ √(2*Real.pi) := by
    apply Real.le_sqrt_of_sq_le; nlinarith [Real.pi_gt_three]
  rw [h]
  exact ⟨one_div_le_one_div_of_le (by linarith) h₁,one_div_le_one_div_of_le two_pos h₂⟩

theorem window_ratio {k : ℕ} {τ w : ℝ} (hw : 0 < w) (hw₁ : 10*w*(k+2:ℕ) ≤ 1) (hτ : 0 ≤ τ)
    (hτ₁ : 3840*τ*(k+2:ℕ) ≤ w) :
    w/4 ≤ Km (1/(16*(k+2:ℕ))) τ w ∧ Km (1/(16*(k+2:ℕ))) τ w ≤ 1 ∧
      (w/4)^(k+1) ≤ (Km (1/(16*(k+2:ℕ))) τ w)^(k+1) ∧
      ((k+2)*((Kp (1/(16*(k+2:ℕ))) τ w)^k*√(k+1))/(Km (1/(16*(k+2:ℕ))) τ w)^(k+1))^2 ≤
        144*(k+2)^3/w^2 := by
  obtain ⟨hφ₁,hφ₂⟩ := phi_bounds
  set φ := LastTools.phi 0
  set M : ℝ := ((k+2:ℕ):ℝ) with hMdef
  have hMk : M = k+2 := by rw [hMdef]; push_cast; ring
  have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hM : 2 ≤ M := by linarith
  have hM₀ : 0 < M := by linarith
  let x : ℝ := 1/M
  have hx : 0 < x := by positivity
  have hx₁ : x ≤ 1/2 := one_div_le_one_div_of_le two_pos hM
  have hxM : x*M = 1 := by simp only [x]; field_simp
  have hb : 1/(16*M) = x/16 := by simp only [x]; field_simp
  have hwx : 10*w ≤ x := by simp only [x]; rw [le_div_iff₀ hM₀]; exact hw₁
  have hτx : 80*τ ≤ w*φ*(x/16) := by
    have h₁ : 3840*τ ≤ w*x := by
      have : 3840*τ*M*x ≤ w*x := mul_le_mul_of_nonneg_right hτ₁ hx.le
      calc
        3840*τ = 3840*τ*M*x := by rw [mul_assoc _ M x,mul_comm M x,hxM,mul_one]
        _ ≤ _ := this
    have h₂ : w*x*(1/3) ≤ w*x*φ := mul_le_mul_of_nonneg_left hφ₁ (by positivity)
    nlinarith
  rw [hb]
  let u := w*φ
  have hu : 0 < u := by have : 0 < φ := by linarith
                        positivity
  have hKm : u*(1-x/4) ≤ Km (x/16) τ w := by
    unfold Km
    change _ ≤ u*(1-x/16)*(1-2*(2*w)^2)-80*τ
    have h₁ : 2*(2*w)^2 ≤ x/12 := by nlinarith
    have h₂ : 1-x/16-x/12 ≤ (1-x/16)*(1-2*(2*w)^2) := by nlinarith [sq_nonneg w]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hu.le]
  have hKp : Kp (x/16) τ w ≤ u*(1+3*x/16) := by
    unfold Kp
    change u*(1+2*(x/16))+80*τ ≤ _
    nlinarith
  have hKp₀ : 0 ≤ Kp (x/16) τ w := by
    unfold Kp; change 0 ≤ u*(1+2*(x/16))+80*τ; positivity
  have h₁ : w/4 ≤ Km (x/16) τ w := by
    refine le_trans ?_ hKm
    have : w*(1/3) ≤ u := mul_le_mul_of_nonneg_left hφ₁ hw.le
    nlinarith
  have hKm₀ : 0 < Km (x/16) τ w := lt_of_lt_of_le (by positivity) h₁
  have h₂ : Km (x/16) τ w ≤ 1 := by
    unfold Km
    change u*(1-x/16)*(1-2*(2*w)^2)-80*τ ≤ 1
    have hu₁ : u ≤ 1 := by simp only [u]; nlinarith
    have h₃ : (1-x/16)*(1-2*(2*w)^2) ≤ 1 := by
      have : 0 ≤ 2*(2*w)^2 := by positivity
      nlinarith
    nlinarith
  refine ⟨h₁,h₂,pow_le_pow_left₀ (by positivity) h₁ _,?_⟩
  have h₃ : Kp (x/16) τ w ≤ Km (x/16) τ w*(1+x) := by
    refine hKp.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hKm (by linarith)))
    have : 1+3*x/16 ≤ (1-x/4)*(1+x) := by nlinarith
    calc
      _ ≤ u*((1-x/4)*(1+x)) := mul_le_mul_of_nonneg_left this hu.le
      _ = _ := by ring
  have h₄ : (1+x)^k ≤ 3 := by
    calc
      (1+x)^k ≤ (Real.exp x)^k := pow_le_pow_left₀ (by linarith) (by
        linarith [Real.add_one_le_exp x]) k
      _ = Real.exp (k*x) := (Real.exp_nat_mul k x).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h₅ : (Kp (x/16) τ w)^k ≤ 3*(Km (x/16) τ w)^k := by
    calc
      _ ≤ (Km (x/16) τ w*(1+x))^k := pow_le_pow_left₀ hKp₀ h₃ k
      _ = (1+x)^k*(Km (x/16) τ w)^k := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₄ (by positivity)
  have h₆ : (k+2)*((Kp (x/16) τ w)^k*√(k+1))/(Km (x/16) τ w)^(k+1) ≤
      12*(k+2)*√(k+1)/w := by
    rw [div_le_div_iff₀ (by positivity) hw]
    calc
      _ ≤ (k+2)*((3*(Km (x/16) τ w)^k)*√(k+1))*w := by gcongr
      _ = 12*(k+2)*√(k+1)*((Km (x/16) τ w)^k*(w/4)) := by ring
      _ ≤ 12*(k+2)*√(k+1)*((Km (x/16) τ w)^k*Km (x/16) τ w) := by gcongr
      _ = _ := by rw [pow_succ]
  calc
    _ ≤ (12*(k+2)*√(k+1)/w)^2 := pow_le_pow_left₀ (by positivity) h₆ 2
    _ = 144*(k+2)^2*(k+1)/w^2 := by
      rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]; ring
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg ((k:ℝ)+2)]

end WindowRepairs
