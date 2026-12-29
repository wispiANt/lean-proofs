module

public import GeneralPosition.Mass

@[expose] public section

namespace Cascade.Two
noncomputable section

-- Starting with a single release is enough with this choice of depth.
theorem depth_exists (D : ℕ) (hd : 400000 ≤ D) :
    ∃ K : ℕ, 1 ≤ K ∧ 400000*K ≤ 14*D ∧ (D:ℝ) < (1.001:ℝ)^(2^K-1) := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    by_cases hs : D < 800000
    · refine ⟨14,by decide,by omega,?_⟩
      have h : (D:ℝ) < 800000 := by exact_mod_cast hs
      generalize he : (2^14-1 : ℕ) = m
      refine h.trans_le ?_
      calc
        (800000:ℝ) ≤ 1.1^160 := by norm_num
        _ ≤ ((1.001:ℝ)^100)^160 := by
          apply pow_le_pow_left₀ (by norm_num)
          norm_num
        _ ≤ (1.001:ℝ)^m := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨K,hK,hk,h⟩ := ih (D/2) (by omega) (by omega)
    refine ⟨K+1,by omega,by omega,?_⟩
    have hD : (D:ℝ) ≤ 2*↑(D/2)+1 := by exact_mod_cast (show D ≤ 2*(D/2)+1 by omega)
    have hn : (3:ℝ) ≤ ↑(D/2) := by exact_mod_cast (show 3 ≤ D/2 by omega)
    calc
      (D:ℝ) < ((1.001:ℝ)^(2^K-1 : ℕ))^2 := by nlinarith
      _ ≤ (1.001:ℝ)^(2^(K+1)-1 : ℕ) := by
        rw [← pow_mul,pow_succ (2:ℕ) K]
        exact pow_le_pow_right₀ (by norm_num) (by omega)

def rate (V : ℝ) : ℕ → ℝ
  | 0 => 1/V
  | j+1 => Real.sqrt (rate V j)

variable {V : ℝ}

theorem rate_bounds (hv : 1 ≤ V) (j : ℕ) : 0 ≤ rate V j ∧ rate V j ≤ 1 := by
  induction j with
  | zero =>
    rw [rate]
    exact ⟨by positivity,div_le_self (by norm_num) hv⟩
  | succ j ih =>
    rw [rate]
    exact ⟨by positivity,by simpa using Real.sqrt_le_sqrt ih.2⟩

theorem rate_power (hv : 1 ≤ V) (j : ℕ) : rate V j ^ (2^j : ℕ) = 1/V := by
  induction j with
  | zero => simp [rate]
  | succ j ih =>
    rw [rate,pow_succ (2:ℕ),mul_comm,pow_mul,Real.sq_sqrt (rate_bounds hv j).1,ih]

theorem rate_contra {D K : ℕ} (hd : 400000 ≤ D) (_hk : 1 ≤ K)
    (he : (D:ℝ) < 1.001^(2^K-1 : ℕ)) (hv : 1.001*D < V) (hc : rate V K*V ≤ D) :
    False := by
  have hD : (400000:ℝ) ≤ D := by exact_mod_cast hd
  have hl : 1 ≤ V := by linarith
  have h := pow_le_pow_left₀ (mul_nonneg (rate_bounds hl K).1 (by linarith)) hc (2^K : ℕ)
  have hm : 0 < (2:ℕ)^K := by positivity
  rw [mul_pow,rate_power hl,← Nat.sub_add_cancel hm,pow_succ,pow_succ] at h
  have hp : (1.001*(D:ℝ))^(2^K-1 : ℕ) ≤ V^(2^K-1 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hv.le _
  rw [mul_pow] at hp
  have hi := mul_lt_mul_of_pos_right he (show 0 < (D:ℝ)^(2^K-1 : ℕ) by positivity)
  have ht : 1/V*(V^(2^K-1 : ℕ)*V) = V^(2^K-1 : ℕ) := by field_simp
  rw [ht] at h
  linarith only [hp,hi,h]

end
end Cascade.Two
