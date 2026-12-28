module

public import Balance
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace AllColours

/-- Section 6, index zero beyond the mesh. Keep the same terminal
    multiplier throughout the average. This bounds the paper's envelope. -/
theorem tailEstimate {r : ℕ} (hr : 4 ≤ r) {L C : ℝ} (hl : 4 ≤ L) (hu : L ≤ r)
    (hc : 0 ≤ C)
    (left : (1+4/3)*(9/8)^2 ≤ C*(L*(7/8)*(4/3-1)+43/8))
    (right : (1+2)*(9/8)^2 ≤ C*(L*(7/8)*(2-1)+43/8)) {s t : ℝ} (hs : 5/2 ≤ s)
    (hsr : s < r) (ht : 4/3 ≤ t) (ht' : t ≤ 2) :
    let Q := 1 - s/r
    let T := t + s/r
    let D := 1 + (t-1)*Q^r
    (1+t)*D / ((r:ℝ)*T/D - ((r:ℝ)-1)*Q) ≤ C := by
  intro Q T D
  have rr : (4:ℝ) ≤ r := by exact_mod_cast hr
  have rp : 0 < (r:ℝ) := by linarith
  have sp : 0 < s := by linarith
  have xp : 0 < s/r := by positivity
  have qp : 0 < Q := sub_pos.mpr ((div_lt_one rp).mpr hsr)
  have qu : Q ≤ 1 := sub_le_self _ xp.le
  have pow : Q^r ≤ 1/8 := by
    have h : Q ≤ Real.exp (-(s/r)) := by
      unfold Q
      linarith [Real.add_one_le_exp (-(s/r))]
    apply (pow_le_pow_left₀ qp.le h r).trans
    rw [← Real.exp_natCast_mul,mul_neg,mul_div_cancel₀ _ rp.ne',Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have e : 8 ≤ Real.exp (1+1+1/2) := by
      rw [Real.exp_add,Real.exp_add]
      have h1 : 8/3 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : 3/2 ≤ Real.exp (1/2) := by linarith [Real.add_one_le_exp (1/2)]
      exact le_trans (by norm_num : (8:ℝ) ≤ 8/3*(8/3)*(3/2))
        (mul_le_mul (mul_self_le_mul_self (by norm_num) h1) h2 (by norm_num) (by positivity))
    exact e.trans (Real.exp_le_exp.mpr (by linarith))
  have dp : 0 < D := by
    have : 0 < t-1 := by linarith
    unfold D
    positivity
  have d : D ≤ 9/8 := by
    unfold D
    nlinarith [mul_le_mul_of_nonneg_right (show t-1 ≤ 1 by linarith) (pow_nonneg qp.le r)]
  have gap : 7/8*(t-1) ≤ t-D := by
    unfold D
    nlinarith [mul_le_mul_of_nonneg_left pow (show 0 ≤ t-1 by linarith)]
  have d1 : 1 ≤ D := by
    have : 0 ≤ t-1 := by linarith
    unfold D
    exact le_add_of_nonneg_right (by positivity)
  have qbound : ((r:ℝ)-1)*Q ≤ (r:ℝ)-1-15/8 := by
    unfold Q
    have rx : (r:ℝ)*(s/r) = s := mul_div_cancel₀ _ rp.ne'
    nlinarith [mul_le_mul_of_nonneg_right rr xp.le]
  have lower : L*(7/8)*(t-1)+43/8 ≤ ((r:ℝ)*T/D - ((r:ℝ)-1)*Q)*D := by
    rw [sub_mul,div_mul_cancel₀ _ dp.ne']
    have hq := mul_le_mul_of_nonneg_right qbound dp.le
    have hgap := mul_le_mul hu gap (by linarith) rp.le
    unfold T
    nlinarith only [hq,hgap,hs,d1,mul_div_cancel₀ s rp.ne']
  have den : 0 < (r:ℝ)*T/D - ((r:ℝ)-1)*Q := by
    have h : 0 ≤ L*(7/8)*(t-1) := by
      have : 0 ≤ t-1 := by linarith
      positivity
    exact pos_of_mul_pos_left (by linarith) dp.le
  apply (div_le_iff₀ den).mpr
  apply le_of_mul_le_mul_right _ dp
  rw [mul_assoc C, mul_assoc (1+t), ← sq]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le d 2)
    (show 0 ≤ 1+t by linarith)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left lower hc)
  linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr ht)]

/-- Two endpoint checks suffice for a complete strip of odds, with
    no upper limit on the rank. -/
def Strip (L : ℕ) (C : ℝ) : Prop :=
  ∀ {r : ℕ}, L ≤ r → ∀ {s t : ℝ}, 5/2 ≤ s → s < r → 4/3 ≤ t → t ≤ 2 →
    let Q := 1 - s/r
    let T := t + s/r
    let D := 1 + (t-1)*Q^r
    (1+t)*D / ((r:ℝ)*T/D - ((r:ℝ)-1)*Q) ≤ C

theorem strips : Strip 4 (5/8) ∧ Strip 16 (3/7) ∧ Strip 64 (1/5) ∧ Strip 256 (1/16) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro r hr s t hs hsr ht ht'
    exact tailEstimate (by omega) (by norm_num) (Nat.cast_le.mpr hr)
      (by norm_num) (by norm_num) (by norm_num) hs hsr ht ht'

end AllColours
