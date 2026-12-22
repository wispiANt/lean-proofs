module

-- Adapted from erdos-frankl-cross EF.Signs (Apache-2.0). Local dependencies and above-half scope.
public import Many.Gain

@[expose] public section


noncomputable section
namespace EF.Weighted
variable {r t a n : ℕ} {q : ℝ}

def limit (q : ℝ) (r : ℕ) := ((1+q)^r-1)/q-r

theorem cost_zero (hr : 3 ≤ r) (hq : 0 < q) :
    cost q r t 0 r = limit q r := by
  have h := gap_formula (q := q) (a := 0) (t := t) (k := r) hr
  simp [S,Finset.sum_range_succ,gain] at h
  unfold limit
  rw [eq_sub_iff_add_eq,eq_div_iff hq.ne']
  linarith

theorem limit_gt (hr : 3 ≤ r) (hw : RangeOK q r) : (r:ℝ)-1 < limit q r := by
  have hq : 0 < q := hw.1
  unfold limit
  rw [lt_sub_iff_add_lt,lt_div_iff₀ hq]
  have bern (m : ℕ) : 1 + (m:ℝ)*q + m*((m:ℝ)-1)*q^2/2 ≤ (1+q)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (1+q) m]
      push_cast
      have nn : (0:ℝ) ≤ m*((m:ℝ)-1) := by
        cases m with
        | zero => simp
        | succ m => push_cast; simp; positivity
      linarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+q by positivity),
        mul_nonneg nn (pow_pos hq 3).le]
  linarith only [bern r,hq,mul_le_mul_of_nonneg_right hw.2 (show 0 ≤ (r:ℝ)*q by positivity)]

theorem diff_zero (hr : 3 ≤ r) (hq : 0 < q) :
    diff q r t 0 = t-limit q r := by simp [diff,gain,cost_zero hr hq]

theorem diff_drop (hr : 3 ≤ r) (hw : RangeOK q r) (h : diff q r t a ≤ 0) :
    diff q r t (a+1) < 0 := by
  have hq : 0 < q := hw.1
  unfold diff at *
  apply sub_neg.mpr
  by_cases ht : (t:ℝ) ≤ r-1
  · apply lt_of_lt_of_le _ (cost_mono (t := t) (k := r) hr hq (Nat.zero_le (a+1)))
    dsimp only
    rw [cost_zero hr hq]
    apply lt_of_le_of_lt _ (limit_gt hr hw)
    unfold gain
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine lt_of_lt_of_le ?_ (cost_mono (t := t) (k := r) hr hq (Nat.le_succ a))
  apply lt_of_lt_of_le _ (sub_nonpos.mp h)
  unfold gain
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith

theorem single_gap (hr : 3 ≤ r) (ha : r*(a+1) ≤ n-t) :
    single q r n t (a+1)-single q r n t a =
      diff q r t a * ((1+q)^(n-t-r*(a+1))*((t+r*a).choose a*q^(a+1))) := by
  have he : n-t-r*a = n-t-r*(a+1)+r := by rw [Nat.mul_add,Nat.mul_one] at *; omega
  unfold single diff
  rw [he,pow_add,mul_assoc,← mul_sub,show t+r*(a+1) = t+r*a+r by ring,
    gap_formula hr,mul_left_comm]

theorem sign_iff (hr : 3 ≤ r) (hq : 0 < q) (ha : r*(a+1) ≤ n-t) :
    (single q r n t (a+1) ≤ single q r n t a ↔ diff q r t a ≤ 0) ∧
    (single q r n t (a+1) < single q r n t a ↔ diff q r t a < 0) := by
  have hp : (0:ℝ) < (t+r*a).choose a := by exact_mod_cast Nat.choose_pos (base_le hr)
  have h : 0 < (1+q)^(n-t-r*(a+1))*((t+r*a).choose a*q^(a+1)) := by positivity
  rw [← sub_nonpos,← sub_neg,single_gap hr ha]
  exact ⟨by simpa using (mul_le_mul_iff_left₀ h (b := diff q r t a) (c := 0)),
    by simpa using (mul_lt_mul_iff_left₀ h (b := diff q r t a) (c := 0))⟩
end EF.Weighted
