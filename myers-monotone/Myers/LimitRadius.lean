module

public import Myers.LimitRatio

@[expose] public section

namespace Myers.K7.Limit

theorem rank_upper (s i : ℕ) :
    (s.factorial : ℚ) * B s i ≤ (((2:ℚ)*i+s+1)/2)^s := by
  induction s using Nat.twoStepInduction generalizing i with
  | zero => simp [B,R,w_choose]
  | one => simp [B,R,w_choose];linarith
  | more s ih _ =>
    have he : ((s+2).factorial : ℚ)*B (s+2) i =
        ((i:ℚ)+1)*(i+s+2:ℚ) * (s.factorial * B s (i+1)) := by
      rw [B_succ_s,B_succ_s,B_succ,Nat.factorial_succ,Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [he,pow_add]
    specialize ih (i+1)
    rw [Nat.cast_succ] at ih
    push_cast
    rw [mul_comm (_^s)]
    have hk : 0 ≤ (s.factorial:ℚ)*B s (i+1) := mul_nonneg (by positivity) (Bpos _ _).le
    have hq : ((i:ℚ)+1)*(i+s+2:ℚ) ≤ ((2*i+(s+2:ℚ)+1)/2)^2 := by
      nlinarith [sq_nonneg ((s:ℚ)+1)]
    rw [show ((2:ℚ)*((i:ℚ)+1)+s+1)/2=(2*i+(s+2:ℚ)+1)/2 by ring] at ih
    exact mul_le_mul hq ih hk (sq_nonneg _)

theorem rank_root {s h i : ℕ} {o : Bool} (hs : 2 ≤ s) (hs' : s ≤ 28)
    (hi : 3 * X o s h < B s i) :
    root3 s * N o s h ≤ 2*i+s+1 := by
  obtain ⟨_,_,_,_,hp,_⟩ := checks s hs hs'
  have hn : 0 ≤ N o s h := by unfold N; positivity
  have hf : 0 < (s.factorial : ℚ) := by positivity
  rw [X,← mul_div_assoc,div_lt_iff₀ hf,mul_comm _ (s.factorial:ℚ)] at hi
  have he : (root3 s*(N o s h/2))^s ≤ ((2*i+s+1:ℚ)/2)^s := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans (hi.le.trans (rank_upper s i))
  by_contra! hl
  exact he.not_gt (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega))

end Myers.K7.Limit
