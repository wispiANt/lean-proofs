module

public import EF.Roots

@[expose] public section
namespace EF.Weighted
variable {q x y : ℝ} {r : ℕ}

theorem test_point (hu : x < 191/1000) (hy : 0 ≤ y)
    (h : x*(1-x)^3 < y*(1-y)^3) : x < y := by
  by_contra! hf
  have e : 0 ≤ (1-x)^3 - y*((1-x)^2+(1-x)*(1-y)+(1-y)^2) := by
    have u1 : 0 ≤ 1-x := by linarith
    have u2 : 0 ≤ 1-y := by linarith
    have e1 : 1/2 < (1-x)^3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 809/1000) (by linarith : 809/1000 ≤ 1-x) 3
      linarith
    have e2 : (1-x)^2+(1-x)*(1-y)+(1-y)^2 ≤ 3*(1-y)^2 := by nlinarith
    have e3 : 3*y*(1-y)^2 ≤ 4/9 := by nlinarith [mul_nonneg (sq_nonneg (1-3*y)) (show 0 ≤ 4-3*y by linarith)]
    linarith [mul_le_mul_of_nonneg_left e2 hy]
  linarith only [h,mul_nonneg (sub_nonneg.mpr hf) e]

theorem power_lower (hw : 1 ≤ q) (hr : 4 ≤ r) :
    (2:ℝ)^r*q^2 ≤ (1+q)^r := by
  induction r,hr using Nat.le_induction with
  | base =>
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 4*q by linarith)
      (show 4*q ≤ (1+q)^2 by nlinarith) 2
    linarith
  | succ r hr ih =>
    rw [pow_succ,pow_succ,mul_right_comm]
    exact mul_le_mul ih (by linarith) (by norm_num) (pow_nonneg (by linarith) _)

theorem four_root (hw : 1 ≤ q) (hx : 0 ≤ x) (hl : (1+q)*x < q)
    (hr : 4 ≤ r) (h : (1+q)^r*x*(1-x)^(r-1) ≤ q) :
    x < 81/1000 ∧ 3*2^(r-2)*q*x < 1 ∧ (1+q)^3*x < 1 := by
  have hq : 0 < q := by linarith
  have u := (three_root hw hx hl (by omega : 3 ≤ r) h).1
  have hh : 0 ≤ 1-x := by linarith
  have h4 : (1+q)^4*x*(1-x)^3 ≤ q := descend (by decide : 3 ≤ 4) hw hx hl hr h
  have aux (y : ℝ) (hy : 0 ≤ y) (he : q < (1+q)^4*y*(1-y)^3) : x < y := by
    apply test_point u hy
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1+q)^4 by positivity)
    simpa only [mul_assoc] using h4.trans_lt he
  have h1 : x < 81/1000 := by
    apply aux _ (by norm_num)
    have hq2 : q ≤ q^2 := by nlinarith
    linarith only [hq,power_lower hw (le_refl 4),hq2]
  have h3 : (1+q)^3*x < 1 := by
    rw [mul_comm,← lt_div_iff₀ (by positivity)]
    let y := 1/(1+q)^3
    have hy : 0 ≤ y := by unfold y;positivity
    have e : (1+q)^3*y = 1 := by unfold y;field_simp
    have hle : y ≤ 1 := by unfold y;exact div_le_self (by norm_num) (one_le_pow₀ (by linarith))
    have b : 1-3*y ≤ (1-y)^3 := by nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 3-y by linarith)]
    have he : 3*(1+q)*y < 1 := by
      have ht : 3*(1+q) < (1+q)^3 := by
        have h2 : 0 < (1+q)^2-3 := by nlinarith
        linarith only [mul_pos h2 (show 0 < 1+q by positivity)]
      exact (mul_lt_mul_of_pos_right ht (by unfold y;positivity : 0 < y)).trans_eq e
    apply aux y hy
    rw [pow_succ,mul_right_comm _ _ y,e,one_mul]
    linarith only [he,mul_le_mul_of_nonneg_left b (show 0 ≤ 1+q by positivity)]
  refine ⟨h1,?_,h3⟩
  have test : 2^r*x*(1-x)^(r-1)*q ≤ 1 := by
    apply le_of_mul_le_mul_right _ hq
    linarith only [h,mul_le_mul_of_nonneg_right (power_lower hw hr)
      (show 0 ≤ x*(1-x)^(r-1) by positivity)]
  have sr := small_root hx (by linarith) hr
    (le_trans (le_mul_of_one_le_right (by positivity) hw) test)
  have growth : (4:ℝ)*(r-1:ℕ) ≤ 3*2^(r-2) := by
    clear * - hr
    induction r,hr using Nat.le_induction with
    | base => norm_num
    | succ r hr ih =>
      rw [show r+1-2 = r-2+1 by omega,pow_succ,Nat.add_sub_cancel]
      rw [Nat.cast_sub (by omega),Nat.cast_one] at ih
      have : (4:ℝ) ≤ r := by exact_mod_cast hr
      linarith
  have bern : 1-((r-1:ℕ):ℝ)*x ≤ (1-x)^(r-1) := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -x) (by linarith) (r-1)
  have lower : 3/4 < (1-x)^(r-1) := by linarith [mul_le_mul_of_nonneg_right growth hx]
  rcases hx.eq_or_lt with e|e
  · rw [← e];simp
  rw [show r = r-2+2 by omega,pow_add] at test
  rw [show r-2+2 = r by omega] at test
  linarith only [test,mul_lt_mul_of_pos_left lower (show 0 < 2^(r-2)*x*q by positivity)]
end EF.Weighted
