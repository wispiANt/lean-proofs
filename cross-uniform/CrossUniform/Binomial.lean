module

public import CrossUniform.Cost

@[expose] public section

namespace CrossUniform.Numeric
noncomputable section

def down (s r K L : ℕ) (j : ℕ) := dn (s+1) K j * dn (r+1) L j
def upward (s r K L : ℕ) (j : ℕ) := up (s+1) K j * up (r+1) L j
def invRate (s r K L : ℕ) := x (s+1) K * x (r+1) L
def central (s r K L : ℕ) := low s K 0 * low r L 0

variable {s r K L j : ℕ}

theorem low_pos (s K : ℕ) : 0 < low s K 0 := by
  rw [low,ite_eq_left (Nat.zero_le _),Nat.sub_zero]
  exact_mod_cast Nat.choose_pos (Nat.le_add_right s K)

theorem central_pos (s r K L : ℕ) : 0 < central s r K L :=
  mul_pos (low_pos ..) (low_pos ..)

theorem lower_seq (hK : s+1 ≤ K) (hL : r+1 ≤ L) (j : ℕ) :
    low s K j * low r L j =
      invRate s r K L ^ j * seq (down s r K L) j * central s r K L := by
  induction j with
  | zero => simp [central,seq]
  | succ j ih =>
    rw [low_step s K j hK,low_step r L j hL,seq,pow_succ]
    unfold down invRate at *
    linarith only [congrArg (fun z : ℝ => z*x (s+1) K*x (r+1) L*dn (s+1) K j*dn (r+1) L j) ih]

theorem upper_seq (hK : s+1 ≤ K) (hL : r+1 ≤ L) (j : ℕ) :
    invRate s r K L ^ (j+1) * (high s K j * high r L j) =
      seq (upward s r K L) j * central s r K L := by
  induction j with
  | zero =>
    simp only [seq,Nat.zero_add,pow_one,one_mul,invRate,central]
    rw [mul_mul_mul_comm,high_zero s K hK,high_zero r L hL]
  | succ j ih =>
    rw [pow_succ _ (j+1),mul_assoc,invRate,mul_mul_mul_comm (x _ _),
      high_step s K j hK,high_step r L j hL,seq]
    unfold invRate upward at *
    linarith only [congrArg (fun z : ℝ => z*up (s+1) K j*up (r+1) L j) ih]

theorem binomial_tails (hK : s+1 ≤ K) (hL : r+1 ≤ L) (hw : invRate s r K L < 1)
    {H : ℤ → ℝ}
    (hl : ∀ j : ℕ, H (-j) - H (-(↑(j+1:ℕ))) = low s K j * low r L j)
    (hu : ∀ j : ℕ, H (j+1) - H j = high s K j * high r L j)
    (hf : ∃ n : ℕ, ∀ j : ℕ, n ≤ j → H (-j) = 0) :
    Tails (invRate s r K L) (down s r K L) (upward s r K L)
      (fun j => H (-j)/central s r K L) (fun j => H j/central s r K L) := by
  have hs := Nat.succ_pos s
  have hr := Nat.succ_pos r
  have hp := central_pos s r K L
  refine ⟨mul_pos (xpos hs hK) (xpos hr hL),hw,fun j => mul_nonneg (dn_nonneg ..) (dn_nonneg ..),
    fun j => mul_nonneg (up_nonneg ..) (up_nonneg ..),?_,?_,?_,?_,?_,by simp,?_⟩
  · intro j
    exact (mul_le_of_le_one_right (dn_nonneg ..) (dn_lt hr hL j).le).trans_lt (dn_lt hs hK j)
  · intro j
    exact (mul_le_of_le_one_right (up_nonneg ..) (up_lt hr hL j).le).trans_lt (up_lt hs hK j)
  · intro i j hij
    exact mul_le_mul (dn_anti hs hK hij) (dn_anti hr hL hij) (dn_nonneg ..) (dn_nonneg ..)
  · intro j
    rw [← sub_div,hl,lower_seq hK hL,mul_div_cancel_right₀ _ hp.ne']
  · intro j
    rw [← sub_div,Nat.cast_add,Nat.cast_one,hu,← mul_div_assoc,upper_seq hK hL,
      mul_div_cancel_right₀ _ hp.ne']
  · obtain ⟨n,hn⟩ := hf
    exact ⟨n,fun j hj => by rw [hn _ hj,zero_div]⟩

theorem active (hs : 0 < s) (hr : 0 < r) (hk : s+1 < K) (hl : r+1 < L) :
    Active (invRate s r K L) (down s r K L) (upward s r K L) := by
  intro j hp
  have range : j < s+1 ∧ j < r+1 := by
    have h : 0 < low s K j * low r L j := by
      rw [lower_seq hk.le hl.le]
      exact mul_pos (mul_pos (pow_pos (mul_pos (xpos (Nat.succ_pos s) hk.le)
        (xpos (Nat.succ_pos r) hl.le)) _) hp) (central_pos ..)
    unfold low at h
    split at h <;> split at h <;> first | omega | simp at h
  have f := factor (by omega : 2 ≤ s+1) hk range.1
  have g := factor (by omega : 2 ≤ r+1) hl range.2
  exact ⟨mul_le_mul f.order g.order g.low (up_nonneg ..),combine f g⟩

end
end CrossUniform.Numeric
