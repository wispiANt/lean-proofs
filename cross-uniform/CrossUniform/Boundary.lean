module

public import CrossUniform.Binomial

@[expose] public section

namespace CrossUniform.Numeric
noncomputable section

theorem edge_bound {K L r : ℕ} (hk : 1 ≤ K) (hl : r+1 ≤ L) (hw : invRate 0 r K L < 1) :
    upward 0 r K L 0 < (1-invRate 0 r K L)^2 := by
  by_cases e : K = 1
  · have hz : up 1 K 0 = 0 := by simp [up,e]
    rw [upward,show 0+1 = 1 from rfl,hz,zero_mul]
    exact sq_pos_of_pos (sub_pos.mpr hw)
  have h1 : x 1 K ≤ 1/2 := by
    have hp : (0:ℝ) < K := by exact_mod_cast hk
    unfold x
    rw [div_le_iff₀ hp,Nat.cast_one]
    linarith [show (2:ℝ) ≤ K by exact_mod_cast (by omega : 2 ≤ K)]
  have h2 : invRate 0 r K L ≤ x 1 K :=
    mul_le_of_le_one_right (xpos one_pos hk).le (xle (Nat.succ_pos r) hl)
  have he : up 1 K 0 = (1-x 1 K)/2 := by
    have eq := xeq one_pos hk
    rw [up,Nat.cast_sub hk]
    push_cast at eq ⊢
    rw [show (1:ℝ)+(0+1) = 2 by norm_num]
    linarith
  have h3 := mul_lt_mul_of_pos_left (up_lt (Nat.succ_pos r) hl 0)
    (show 0 < up 1 K 0 by rw [he];linarith)
  change up 1 K 0 * _ < _
  apply h3.trans_le
  rw [he,mul_one]
  have hp := sub_pos.mpr hw
  nlinarith [mul_nonneg (show 0 ≤ 1-invRate 0 r K L by linarith)
    (show 0 ≤ 1-invRate 0 r K L-1/2 by linarith)]

variable {s r K L : ℕ} {A B : ℕ → ℝ}

theorem end_survival {w : ℝ} {c b : ℕ → ℝ} (h : Tails w c b A B)
    (hb : b 0 < (1-w)^2) : Survival w c b A := by
  intro j hj
  have le : seq b j ≤ b 0 := by
    induction j,hj using Nat.le_induction with
    | base => simp [seq]
    | succ j _ ih =>
      rw [seq]
      exact (mul_le_of_le_one_right (seq_nn h.bnn _) (h.bl j).le).trans ih
  have hh : root (seq b j) < 1-w := by
    nlinarith [root_sq (seq_nn h.bnn j),h.wl]
  exact hh.trans_le ((le_mul_of_one_le_right (sub_nonneg.mpr h.wl.le) h.low_zero).trans
    (le_add_of_nonneg_right (mul_nonneg (root_nn _) (root_nn _))))

theorem all_survival (hk : s+1 ≤ K) (hl : r+1 ≤ L)
    (hs : 0 < s → s+1 < K) (hr : 0 < r → r+1 < L)
    (h : Tails (invRate s r K L) (down s r K L) (upward s r K L) A B) :
    Survival (invRate s r K L) (down s r K L) (upward s r K L) A := by
  rcases Nat.eq_zero_or_pos s with e|e
  · subst s
    exact end_survival h (edge_bound hk hl h.wl)
  rcases Nat.eq_zero_or_pos r with f|f
  · subst r
    apply end_survival h
    have eq : invRate s 0 K L = invRate 0 s L K := mul_comm _ _
    rw [eq,show upward s 0 K L 0 = upward 0 s L K 0 from mul_comm _ _]
    exact edge_bound hl hk (eq ▸ h.wl)
  exact h.survival (active e f (hs e) (hr f))

end
end CrossUniform.Numeric
