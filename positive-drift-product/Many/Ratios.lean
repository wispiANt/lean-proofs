module

-- Trimmed copy for the unequal-bias theorem: imports changed only.
-- Adapted from ThreeWise.Ratios (Apache-2.0). Add the uncorrected upward bound.
public import Many.WeightedShadow

@[expose] public section

noncomputable section
namespace ThreeWise
variable {n k s : ℕ}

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

theorem upward (hn : 5*k ≤ n) (hs : s < k) :
    bin n (k+s)*odds n k^s ≤ bin n k := by
  induction s with
  | zero => simp
  | succ s ih =>
    have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h := up_step hn (show s < k by omega)
    have hp := odds_pos (show k < n by omega) (by omega)
    have b : bin n (k+(s+1))*odds n k ≤ bin n (k+s) := by
      apply le_of_mul_le_mul_right _ kp
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg
        (bin_pos (by omega)).le hp.le)) h
    rw [pow_succ',← mul_assoc]
    exact (mul_le_mul_of_nonneg_right b (pow_pos hp _).le).trans (ih (by omega))
end ThreeWise
