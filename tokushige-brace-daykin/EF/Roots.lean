module

public import EF.WeightedFrequency

@[expose] public section

namespace EF.Weighted
variable {q x : ℝ} {r : ℕ}

theorem descend {k : ℕ} (hk : 3 ≤ k) (hw : 1 ≤ q) (hx : 0 ≤ x) (hl : (1+q)*x < q)
    (hr : k ≤ r) (h : (1+q)^r*x*(1-x)^(r-1) ≤ q) :
    (1+q)^k*x*(1-x)^(k-1) ≤ q := by
  induction r,hr using Nat.le_induction with
  | base => exact h
  | succ r hr ih =>
    apply ih
    have hq : 0 < q := by linarith
    have he : 1 ≤ (1+q)*(1-x) := by linarith
    have hh : 0 ≤ 1-x := by nlinarith
    apply le_trans (le_mul_of_one_le_right (by positivity) he)
    rw [pow_succ,Nat.add_sub_cancel] at h
    have e : (1-x)^r = (1-x)^(r-1)*(1-x) := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [e] at h
    linarith only [h]

theorem three_root (hw : 1 ≤ q) (hx : 0 ≤ x) (hl : (1+q)*x < q)
    (hr : 3 ≤ r) (h : (1+q)^r*x*(1-x)^(r-1) ≤ q) :
    x < 191/1000 ∧ (q^2+3*q+1)*x < 1 := by
  have hq : 0 < q := by linarith
  have hp : x*((1+q)*(2+q)-(1+q)^2*x) ≤ 1 := by
    by_contra! hh
    have := mul_pos (sub_pos.mpr hh) (sub_pos.mpr hl)
    have aux := descend (le_refl 3) hw hx hl hr h
    norm_num at aux
    linarith only [this,aux]
  have ub : (1+q)*x ≤ 1/2 := by
    linarith only [hp,mul_le_mul_of_nonneg_left hl.le (show 0 ≤ x*(1+q) by positivity)]
  have u : (1+q)^2*x < 1 := by
    by_contra! le
    have xp : 0 < x := lt_of_le_of_ne hx (by rintro e; rw [← e] at le; norm_num at le)
    linarith only [hp,le,mul_le_mul_of_nonneg_left ub (show 0 ≤ x*(1+q) by positivity),
      show 0 < x*(1+q) by positivity]
  have sm : (q^2+3*q+1)*x < 1 := by
    rcases hx.eq_or_lt with e|e
    · rw [← e];simp
    linarith only [hp,mul_lt_mul_of_pos_left u e]
  have uq : 5*x < 1 := by
    have he : 5 ≤ q^2+3*q+1 := by nlinarith
    linarith only [sm,mul_le_mul_of_nonneg_right he hx]
  have coef : 6-4*x ≤ (1+q)*(2+q)-(1+q)^2*x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (show 4 ≤ (1+q)^2 by nlinarith))
      (sub_nonneg.mpr (show x ≤ 1 by linarith))]
  refine ⟨?_,sm⟩
  by_contra! he
  nlinarith only [hp,mul_le_mul_of_nonneg_left coef hx,
    mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 6-4*(x+191/1000) by linarith)]
end EF.Weighted
