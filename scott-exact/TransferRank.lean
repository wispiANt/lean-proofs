module

public import ClockData

@[expose] public section

/-! Rank comparison for the normalized transfer density.
The lower endpoint of a rank block suffices at every quadrature knot. -/
namespace TwoColours.Cells

private lemma bernoulli_step {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : (n:ℝ)*(b-a) = 1-b) :
    a^n ≤ b^(n+1) := by
  rcases ha.eq_or_lt with h|ha
  · rw [← h,zero_pow (by omega : n ≠ 0)]
    exact pow_nonneg hb _
  have hq := div_nonneg hb ha.le
  have h := one_add_mul_le_pow (show -2 ≤ b/a-1 by linarith) n
  rw [show 1+(b/a-1) = b/a by ring] at h
  rw [pow_succ,← one_le_div (pow_pos ha n),mul_div_right_comm,← div_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hb)
  have hsq := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (b-a))
  field_simp
  nlinarith only [hsq,congrArg (fun t : ℝ => (b-a)*t) he,congrArg (fun t : ℝ => b*t) he]

lemma rankPower_mono {n N : ℕ} (hn : 1 ≤ n) (hle : n ≤ N)
    {t : ℝ} (ht : -(n:ℝ) ≤ t) :
    (1+t/n)^n ≤ (1+t/N)^N := by
  induction N, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have h0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h1 : 0 < ((m+1:ℕ):ℝ) := by positivity
    have hmn : (n:ℝ) ≤ m := by exact_mod_cast hm
    have ha : 0 ≤ 1+t/m := by
      rw [← neg_le_iff_add_nonneg',le_div_iff₀ h0]; linarith
    have hb : 0 ≤ 1+t/((m+1:ℕ):ℝ) := by
      rw [← neg_le_iff_add_nonneg',le_div_iff₀ h1,Nat.cast_add,Nat.cast_one]; linarith
    apply ih.trans (bernoulli_step (hn.trans hm) ha hb ?_)
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    ring

theorem transferWeight_mono {n N : ℕ} (hn : 1 ≤ n) (hle : n ≤ N) (k : ℕ)
    {x u : ℝ} (hx : 0 ≤ x) (hxn : x ≤ n) (hu : 0 ≤ u) :
    (1-x/n)^(n+k)*(1+u/n)^(n-1) ≤ (1-x/N)^(N+k)*(1+u/N)^(N-1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hle' : (n:ℝ) ≤ N := by exact_mod_cast hle
  have hx' : 0 ≤ 1-x/n := sub_nonneg.mpr ((div_le_one hn').mpr hxn)
  have hs : 1-x/n ≤ 1-x/N := sub_le_sub_left (div_le_div_of_nonneg_left hx hn' hle') _
  have hl := rankPower_mono hn hle (neg_le_neg hxn)
  rw [neg_div,neg_div,← sub_eq_add_neg,← sub_eq_add_neg] at hl
  have hr := rankPower_mono hn hle (le_trans (neg_nonpos.mpr hn'.le) hu)
  have hdec : 1+u/N ≤ 1+u/n := by
    exact add_le_add_right (div_le_div_of_nonneg_left hu hn' hle') _
  rw [pow_add,pow_add]
  refine mul_le_mul (mul_le_mul hl (pow_le_pow_left₀ hx' hs _) (pow_nonneg hx' _)
    (pow_nonneg (hx'.trans hs) _)) ?_ (by positivity)
    (mul_nonneg (pow_nonneg (hx'.trans hs) _) (pow_nonneg (hx'.trans hs) _))
  rw [← pow_sub_one_mul (show n ≠ 0 by omega),← pow_sub_one_mul (show N ≠ 0 by omega)] at hr
  exact le_of_mul_le_mul_right (le_trans (mul_le_mul_of_nonneg_left hdec (by positivity)) hr)
    (by positivity)

end TwoColours.Cells
