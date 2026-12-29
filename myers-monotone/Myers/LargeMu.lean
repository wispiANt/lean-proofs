module

public import Myers.LargeRatio

@[expose] public section

/-! Arithmetic estimate. Use the elementary monotonicities
of the two squared Wallis expressions. Bounding the decreasing one at
n=24 is already enough for the dense range. -/
namespace Myers.K7

def wallis (n : ℕ) := B n n / 4^n
def omega₀ (s m : ℕ) := wallis m * wallis s / wallis (s+m)
def mu (s m : ℕ) := omega₀ s m * (1 + 1/(2*(s:ℚ)+2*m+1))

theorem wallis_pos (n) : 0 < wallis n := div_pos (Bpos _ _) (by positivity)
theorem omega₀_pos (s m) : 0 < omega₀ s m :=
  div_pos (mul_pos (wallis_pos _) (wallis_pos _)) (wallis_pos _)
theorem mu_pos (s m) : 0 < mu s m := mul_pos (omega₀_pos _ _) (by positivity)

theorem wallis_step (n : ℕ) :
    wallis (n+1) = wallis n * (2*(n:ℚ)+1)/(2*(n+1)) := by
  rw [wallis,wallis,pow_succ,B_succ,B_succ_s]
  push_cast
  field_simp
  ring

theorem wallis_lower : Monotone fun n : ℕ => wallis n ^ 2 * n := by
  apply monotone_nat_of_le_succ
  intro n
  rw [wallis_step]
  push_cast
  have h := wallis_pos n
  field_simp
  linarith

theorem wallis_upper : Antitone fun n : ℕ => wallis n ^ 2 * (2*(n:ℚ)+1) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [wallis_step]
  push_cast
  have h := wallis_pos n
  field_simp
  linarith

theorem wallis_24 (m : ℕ) (hm : 24 ≤ m) :
    wallis m ^ 2 * m ≤ 161/500 := by
  refine le_trans ?_ (show wallis 24 ^ 2 * (2*(24:ℚ)+1) / 2 ≤ 161/500 by
    have he : Nat.choose 48 24 = 32247603683100 := by
      rw [Nat.choose_eq_factorial_div_factorial (by decide)]
      decide +kernel
    norm_num [wallis,B,R,w_choose,he])
  have h := wallis_upper hm
  dsimp only at h
  push_cast at h
  nlinarith [sq_nonneg (wallis m)]

theorem omega₀_bound (s m : ℕ) (hm : 24 ≤ m) :
    omega₀ s m ^ 2 * (s:ℚ) * m ≤ 161/500 * (s+m) := by
  have h := wallis_lower (Nat.le_add_right s m)
  dsimp only at h
  push_cast at h
  have e := mul_le_mul (wallis_24 m hm) h (by positivity) (by norm_num)
  rw [omega₀]
  have := wallis_pos (s+m)
  field_simp
  linarith

theorem dense_bounds (s m : ℕ) (hs : 1 ≤ s) (hm : 1 ≤ m) (hd : 23*(s+m) ≤ s*m) :
    24 ≤ s ∧ 24 ≤ m ∧ 92 ≤ s+m := by
  have h1 : 24 ≤ s := by by_contra! e; nlinarith
  have h2 : 24 ≤ m := by by_contra! e; nlinarith
  refine ⟨h1,h2,?_⟩
  have t : (s+m)*92 ≤ (s+m)*(s+m) := by
    have hd' : 23*((s:ℤ)+m) ≤ s*m := by exact_mod_cast hd
    have hr : ((s:ℤ)+m)*92 ≤ ((s:ℤ)+m)*((s:ℤ)+m) := by nlinarith [sq_nonneg ((s:ℤ)-m)]
    exact_mod_cast hr
  exact le_of_mul_le_mul_left t (by omega)

theorem mu_le (s m : ℕ) (hs : 1 ≤ s) (hm : 1 ≤ m) (hd : 23*(s+m) ≤ s*m) :
    mu s m ≤ 3/25 := by
  obtain ⟨_,hm',hsm⟩ := dense_bounds s m hs hm hd
  have hd' : 23*((s:ℚ)+m) ≤ s*m := by exact_mod_cast hd
  have hsm' : 92 ≤ (s:ℚ)+m := by exact_mod_cast hsm
  have h0 : omega₀ s m ^ 2 ≤ 7/500 := by
    apply le_of_mul_le_mul_right _ (show 0 < (s:ℚ)+m by linarith)
    linarith [omega₀_bound s m hm',mul_le_mul_of_nonneg_left hd' (sq_nonneg (omega₀ s m))]
  have h1 : omega₀ s m ≤ 119/1000 := by nlinarith
  have h2 : 1+1/(2*(s:ℚ)+2*m+1) ≤ 1+1/185 := by
    gcongr
    linarith
  exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans (by norm_num)

end Myers.K7
