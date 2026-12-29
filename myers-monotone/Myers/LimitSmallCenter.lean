module

public import Myers.LimitSmallBase

@[expose] public section

/-! A uniform estimate 15/16 for each
pair of reflected factors suffices throughout the finite s range. -/
namespace Myers.K7.Limit.Small
open Finset

theorem N_pos (o : Bool) (s h : ℕ) : 0 < N o s h := by unfold N; positivity
theorem X_pos (o : Bool) (s h : ℕ) : 0 < X o s h := by
  have := N_pos o s h
  have := Nat.factorial_pos s
  unfold X
  positivity
theorem Y_pos (o : Bool) (s h : ℕ) : 0 < Y o s h := by
  have := N_pos o s h
  have := Nat.factorial_pos (s+o.toNat)
  unfold Y
  positivity

theorem cutoff_lo (o : Bool) (s : ℕ) (hs : 2 ≤ s) (hs' : s ≤ 28) :
    12*s ≤ cutoff o s ∧ 64 ≤ cutoff o s := by
  cases o <;> interval_cases s <;> decide +kernel

variable {o : Bool} {s h : ℕ}
theorem N_min (hh : cutoff o s - s ≤ h) : N o s (cutoff o s - s) ≤ N o s h := by
  unfold N
  gcongr

theorem pair_lower (hs : 2 ≤ s) (hs' : s ≤ 28) (hh : cutoff o s - s ≤ h)
    (i : ℕ) (hi : i < s) :
    15/16*(N o s h /2)^2 ≤
      ((↑(h/2 : ℕ):ℚ)+1+i)*(↑(h/2 : ℕ)+1+↑(s-1-i : ℕ) : ℚ) := by
  obtain ⟨ha,hb⟩ := cutoff_lo o s hs hs'
  have h1 : 64 ≤ (h:ℚ)+s := by exact_mod_cast (by omega : 64 ≤ h+s)
  have h2 : 12*(s:ℚ) ≤ (h:ℚ)+s := by exact_mod_cast (by omega : 12*s ≤ h+s)
  have h3 : (h:ℚ) ≤ 2*↑(h/2:ℕ)+1 := by exact_mod_cast (by omega : h ≤ 2*(h/2)+1)
  have h4 : 0 ≤ (s:ℚ)-1-i := by
    have : (i:ℚ)+1 ≤ s := by exact_mod_cast hi
    linarith
  have hn : N o s h ≤ 2*↑(h/2:ℕ)+(s:ℚ)+2 := by
    have : (o.toNat:ℚ) ≤ 1 := by cases o <;> norm_num
    unfold N
    linarith
  have h5 := N_le o s h
  have h6 : 64 ≤ N o s h := h1.trans h5
  have h7 : 12*(s:ℚ) ≤ N o s h := h2.trans h5
  have h8 : (s:ℚ)-1 ≥ 0 := by
    have : (2:ℚ) ≤ s := by exact_mod_cast hs
    linarith
  have h9 := mul_self_le_mul_self (show 0 ≤ N o s h -1 by linarith)
    (show N o s h -1 ≤ 2*↑(h/2:ℕ)+(s:ℚ)+1 by linarith)
  rw [Nat.cast_sub (by omega : i ≤ s-1),Nat.cast_sub (by omega : 1 ≤ s)]
  push_cast
  linarith only [h9,mul_nonneg (Nat.cast_nonneg (α:=ℚ) i) h4,
    mul_self_le_mul_self (mul_nonneg (by norm_num : (0:ℚ) ≤ 12) h8)
      (show 12*((s:ℚ)-1) ≤ N o s h by linarith),
    mul_le_mul_of_nonneg_right h6 (N_pos o s h).le,N_pos o s h]

theorem center (hs : 2 ≤ s) (hs' : s ≤ 28) (hh : cutoff o s - s ≤ h) :
    X o s h / 4 < (R s (h/2) : ℚ) := by
  let f (i : ℕ) := (↑(h/2:ℕ):ℚ)+1+i
  have he : (∏ i ∈ range s, f i) = (s.factorial:ℚ) * R s (h/2) := by
    rw [R,w_choose,← Nat.cast_mul,← Nat.ascFactorial_eq_factorial_mul_choose,
      Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
    simp only [f,Nat.cast_add,Nat.cast_one]
  have e : (15/16*(N o s h/2)^2)^s ≤ ((s.factorial:ℚ)*R s (h/2))^2 := by
    rw [← he]
    calc
      _ = ∏ _i ∈ range s, 15/16*(N o s h/2)^2 := by simp
      _ ≤ ∏ i ∈ range s, f i * f (s-1-i) :=
        prod_le_prod₀ (fun _ _ => by positivity)
          (fun i hi => pair_lower hs hs' hh i (mem_range.mp hi))
      _ = _ := by rw [prod_mul_distrib,prod_range_reflect,pow_two]
  have hl : (1:ℚ)/16 < (15/16)^s := by
    exact lt_of_lt_of_le (by norm_num : (1:ℚ)/16 < (15/16)^28)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs')
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  have hn := N_pos o s h
  have hp := mul_lt_mul_of_pos_right hl (show 0 < ((N o s h/2)^s)^2 by positivity)
  rw [mul_pow,← pow_mul,mul_comm 2 s,pow_mul] at e
  rw [X,div_right_comm,div_lt_iff₀ hf]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)

end Myers.K7.Limit.Small
