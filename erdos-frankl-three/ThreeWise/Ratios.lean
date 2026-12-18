module

public import ThreeWise.Geometric
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

noncomputable section
namespace ThreeWise
variable {n k s : ℕ}

def bin (n k : ℕ) : ℝ := n.choose k
def odds (n k : ℕ) : ℝ := (k:ℝ) / ((n:ℝ)-k)
def correction (k : ℕ) : ℝ := ((k:ℝ)-1)/k

theorem bin_pos (h : k ≤ n) : 0 < bin n k := by
  unfold bin
  exact_mod_cast Nat.choose_pos h

theorem odds_pos (h : k < n) (hp : 0 < k) : 0 < odds n k := by
  unfold odds
  exact div_pos (by positivity) (sub_pos.mpr (by exact_mod_cast h))

theorem odds_le (h : 5*k ≤ n) (hp : 0 < k) : odds n k ≤ 1/4 := by
  unfold odds
  rw [div_le_iff₀ (show 0 < (n:ℝ)-k from sub_pos.mpr (by exact_mod_cast (show k < n by omega)))]
  linarith [show 5*(k:ℝ) ≤ n by exact_mod_cast h]

private theorem step (h : k ≤ n) :
    bin n (k+1)*((k:ℝ)+1) = bin n k*((n:ℝ)-k) := by
  unfold bin
  rw [← Nat.cast_sub h]
  exact_mod_cast Nat.choose_succ_right_eq n k

private theorem up_step (hn : 5*k ≤ n) (hs : s < k) :
    bin n (k+(s+1))*odds n k*((k:ℝ)+s+1) ≤ bin n (k+s)*k := by
  have h := step (show k+s ≤ n by omega)
  rw [Nat.cast_add] at h
  rw [← Nat.add_assoc,mul_right_comm, h]
  have h0 := (bin_pos (show k+s ≤ n by omega)).le
  have hp : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast (show k < n by omega))
  unfold odds
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [mul_nonneg (mul_nonneg h0 (Nat.cast_nonneg (α := ℝ) k))
    (Nat.cast_nonneg (α := ℝ) s)]

private theorem up_middle (hn : 5*k ≤ n) (hs : s+2 ≤ k) :
    bin n (k+s)*odds n k^s*((k:ℝ)-1/2) ≤ bin n k*((k:ℝ)-s) := by
  induction s with
  | zero => simp; linarith [bin_pos (show k ≤ n by omega)]
  | succ i ih =>
    have h0 := (odds_pos (show k < n by omega) (by omega)).le
    have h1 := mul_le_mul_of_nonneg_right (up_step (s := i) hn (by omega))
      (pow_nonneg h0 i)
    have h2 : (i:ℝ)+3 ≤ k := by exact_mod_cast hs
    by_cases hi : i = 0
    · subst i
      simp only [pow_zero,Nat.cast_zero,add_zero,mul_one] at h1 ⊢
      apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+1 by positivity)
      have h4 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (k:ℝ)-1/2 by linarith),
        mul_nonneg (bin_pos (show k ≤ n by omega)).le (sub_nonneg.mpr h4)]
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    have h3 : ((k:ℝ)-i)*k ≤ ((k:ℝ)-i-1)*(k+i+1) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr h2)]
    rw [pow_succ,Nat.cast_succ]
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+i+1 by positivity)
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (k:ℝ)-1/2 by linarith),
      mul_le_mul_of_nonneg_right (ih (by omega)) (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left h3 (bin_pos (show k ≤ n by omega)).le]

/-- Corrected upward ratio, including the last step s = k-1. -/
theorem up_ratio (hn : 5*k ≤ n) (hs : s < k) :
    bin n (k+s)*odds n k^s*correction k ≤ bin n k*(1-(s:ℝ)/k) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h0 := (odds_pos (show k < n by omega) (by omega)).le
  unfold correction
  rw [← mul_div_assoc,show 1-(s:ℝ)/k = ((k:ℝ)-s)/k by rw [sub_div,div_self hk.ne']]
  by_cases hm : s+2 ≤ k
  · have hh := up_middle hn hm
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right hk]
    linarith only [hh,mul_nonneg (bin_pos (show k+s ≤ n by omega)).le (pow_nonneg h0 s)]
  obtain _|i := s
  · simp [div_self hk.ne']
    rw [div_le_iff₀ hk]
    nlinarith [bin_pos (show k ≤ n by omega)]
  have he : (k:ℝ) = (i:ℝ)+2 := by exact_mod_cast (show k = i+2 by omega)
  have h1 := mul_le_mul_of_nonneg_right (up_step (s := i) hn (by omega)) (pow_nonneg h0 i)
  have h2 := up_middle (s := i) hn (by omega)
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hk,pow_succ,Nat.cast_succ]
  have hp : 0 < (k:ℝ)-1/2 := by have := Nat.cast_nonneg (α := ℝ) i; linarith
  apply le_of_mul_le_mul_right _ hp
  have h3 := mul_le_mul_of_nonneg_right h1 hp.le
  have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) k)
  rw [he] at h3 h4 ⊢
  apply le_of_mul_le_mul_right _ (show 0 < (i:ℝ)+2+i+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ (i:ℝ)+2-1 by linarith [Nat.cast_nonneg (α := ℝ) i]),
    mul_le_mul_of_nonneg_right h4 (show 0 ≤ (i:ℝ)+2-1 by linarith [Nat.cast_nonneg (α := ℝ) i]),
    bin_pos (show k ≤ n by omega)]

private theorem down_step (h : k < n) (hs : s < k) :
    bin n s ≤ bin n (s+1)*odds n k := by
  unfold odds
  have h0 : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast h)
  have le : (s:ℝ)+1 ≤ k := by exact_mod_cast hs
  rw [← mul_div_assoc,le_div_iff₀ h0]
  linarith only [step (show s ≤ n by omega),
    mul_nonneg (bin_pos (show s ≤ n by omega)).le (show 0 ≤ (k:ℝ)-s by linarith),
    mul_nonneg (bin_pos (show s+1 ≤ n by omega)).le (sub_nonneg.mpr le)]

theorem downward (h : k < n) (hs : s ≤ k) :
    bin n (k-s) ≤ bin n k * odds n k^s := by
  induction s with
  | zero => simp
  | succ i ih =>
    have hd := down_step (s := k-(i+1)) h (by omega)
    rw [show k-(i+1)+1 = k-i by omega] at hd
    rw [pow_succ,← mul_assoc]
    exact hd.trans (mul_le_mul_of_nonneg_right (ih (by omega)) (odds_pos h (by omega)).le)

theorem down_ratio (h : k < n) (hs : s < k) (hp : 0 < s) :
    bin n (k-s-1) ≤ bin n k * (correction k * odds n k^(s+1)) := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h0 : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast h)
  have he : correction k * odds n k = ((k:ℝ)-1)/(n-k) := by
    unfold correction odds
    field_simp
  have ht : bin n (k-s-1) ≤ bin n (k-s)*(correction k * odds n k) := by
    rw [he,← mul_div_assoc,le_div_iff₀ h0]
    have step' := step (show k-s-1 ≤ n by omega)
    rw [show k-s-1+1 = k-s by omega] at step'
    have ht : ((k-s-1:ℕ):ℝ)+1 ≤ (k:ℝ)-1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show k-s-1+1+1 ≤ k by omega)
    linarith only [step',
      mul_nonneg (bin_pos (show k-s ≤ n by omega)).le (sub_nonneg.mpr ht),
      mul_nonneg (bin_pos (show k-s-1 ≤ n by omega)).le
        (show 0 ≤ (k:ℝ)-((k-s-1:ℕ):ℝ) by linarith)]
  have hpos : 0 ≤ correction k * odds n k := by
    rw [he]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega))) h0.le
  exact ht.trans ((mul_le_mul_of_nonneg_right (downward h hs.le) hpos).trans_eq
    (by rw [pow_succ]; ring))

end ThreeWise
