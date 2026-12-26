module

public import KKT.Base

@[expose] public section

namespace KKT

open Finset Real

private lemma pEnd (n : ℕ) (x : ℝ) : P (n+1) x = P n x + x^n := by
  exact sum_range_succ (fun i => x^i) n

private lemma pStart (n : ℕ) (x : ℝ) : P (n+1) x = 1 + x * P n x := by
  have ha : (x - 1) * P n x = x^n - 1 := mul_geom_sum x n
  rw [pEnd]
  linarith

private lemma pPos (n : ℕ) (x : ℝ) (hx : 0 < x) : 0 < P (n+1) x := by
  exact sum_pos (fun i _ => pow_pos hx i) (nonempty_range_iff.mpr (Nat.succ_ne_zero n))

/-- Pair opposite indices of the geometric sum. -/
private lemma pChord (m : ℕ) (hm : 2 ≤ m) (x : ℝ) (hx : 0 < x) (hx' : x ≠ 1) :
    2 * P (m+1) x < ((m : ℝ) + 1) * (1 + x^m) := by
  have haux (i : ℕ) (hi : i ≤ m) : x^i * x^(m-i) = x^m := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  calc
    2 * P (m+1) x = ∑ i ∈ range (m+1), (x^i + x^(m-i)) := by
      rw [sum_add_distrib, two_mul]
      exact congrArg ((P (m+1) x) + ·) (sum_range_reflect (fun i => x^i) (m+1)).symm
    _ < ∑ _i ∈ range (m+1), (1 + x^m) := by
      apply sum_lt_sum
      · intro i hi
        have he := haux i (by simpa using hi)
        rcases hx'.lt_or_gt with h | h
        · nlinarith only [he, mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (n:=i) hx.le h.le))
            (sub_nonneg.mpr (pow_le_one₀ (n:=m-i) hx.le h.le))]
        · nlinarith only [he, mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (n:=i) h.le))
            (sub_nonneg.mpr (one_le_pow₀ (n:=m-i) h.le))]
      · refine ⟨1, mem_range.mpr (by omega), ?_⟩
        have he := haux 1 (by omega)
        rw [pow_one] at he ⊢
        rcases hx'.lt_or_gt with h | h
        · nlinarith only [he, mul_pos (sub_pos.mpr h)
            (sub_pos.mpr (pow_lt_one₀ (n:=m-1) hx.le h (by omega)))]
        · nlinarith only [he, mul_pos (sub_pos.mpr h)
            (sub_pos.mpr (one_lt_pow₀ (n:=m-1) h (by omega)))]
    _ = _ := by simp; ring

private lemma pairUnit (m : ℕ) (hm : 2 ≤ m) (x y : ℝ)
    (hx : 1 < x) (hy : 0 < y) (hxy : x^m * y = 1) :
    (m : ℝ) * (1 / ((m : ℝ) + 1) - 1 / P (m+1) x) +
      (1 / ((m : ℝ) + 1) - 1 / P (m+1) y) < 0 := by
  have hx0 : 0 < x := by linarith
  have hy' : y < 1 := by
    nlinarith only [hxy, mul_pos (sub_pos.mpr (one_lt_pow₀ (n:=m) hx (by omega))) hy]
  have hpm : 0 < P m y := sum_pos (fun i _ => pow_pos hy i) (nonempty_range_iff.mpr (by omega))
  have hpx := pPos m x hx0
  have hpy := pPos m y hy
  have h1 : 2 * (y * P (m+1) x) < ((m : ℝ) + 1) * (1 + y) := by
    linear_combination y * pChord m hm x hx0 hx.ne' + ((m : ℝ) + 1) * hxy
  have h2 := pChord m hm y hy hy'.ne
  have h3 : y * P m y * P (m+1) x < (m : ℝ) * P (m+1) y := by
    linear_combination P m y / 2 * h1 + h2 / 2 -
      ((m : ℝ) + 1) / 2 * (pStart m y) - ((m : ℝ) + 1) / 2 * (pEnd m y)
  have h4 : P (m+1) x * P (m+1) y < (m : ℝ) * P (m+1) y + P (m+1) x := by
    linear_combination h3 + P (m+1) x * pStart m y
  field_simp
  linear_combination ((m : ℝ) + 1) * h4

/-- A strict cross-product comparison of geometric sums, by peeling off
the last term and pairing it with each earlier term. -/
private lemma pCross (d s t : ℝ) (hd : 1 < d) (hs : 0 < s) (hst : s < t)
    (m : ℕ) (hm : 2 ≤ m) :
    P m (d*s) * P m t < P m (d*t) * P m s := by
  have ht := hs.trans hst
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num [P, sum_range_succ]
    nlinarith only [mul_pos (sub_pos.mpr hd) (sub_pos.mpr hst)]
  | succ n hn ih =>
    have hstep :
        P n (d*s) * t^n + (d*s)^n * P n t <
        P n (d*t) * s^n + (d*t)^n * P n s := by
      simp only [P, sum_mul, mul_sum, ← sum_add_distrib]
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
      intro i hi
      have hni := mem_range.mp hi
      have hdiff : t^i * s^n < s^i * t^n := by
        have hh := pow_lt_pow_left₀ hst hs.le (show n-i ≠ 0 by omega)
        calc
          t^i * s^n = t^i * s^i * s^(n-i) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hni.le]
          _ < t^i * s^i * t^(n-i) := mul_lt_mul_of_pos_left hh (by positivity)
          _ = _ := by rw [mul_comm (t^i), mul_assoc, ← pow_add, Nat.add_sub_of_le hni.le]
      simp only [mul_pow]
      nlinarith only [mul_pos (sub_pos.mpr (pow_lt_pow_right₀ hd hni)) (sub_pos.mpr hdiff)]
    rw [pEnd, pEnd, pEnd, pEnd]
    simp only [mul_pow] at hstep ⊢
    linear_combination ih + hstep

private lemma pairDiff (m : ℕ) (x y d w : ℝ) (hy : 0 < y)
    (hd : d * y = x) (hw : w * (P (m+1) x - (1 - x^m * y)) = y * P (m+1) x) :
    (d*w)^m * P (m+1) y - (P m y + x^m) =
      (d*w - 1) * (P m (d*w) * P m y - P m x * P m w) := by
  have hrel : x^m * (1 - w) = (d*w - 1) * P m x := by
    have hn : P (m+1) x - (1 - x^m * y) = x * P m x + x^m * y := by
      rw [pStart]
      ring
    rw [hn, pEnd] at hw
    apply mul_left_cancel₀ hy.ne'
    linear_combination -hw - w * P m x * hd
  have ha : (d*w - 1) * P m (d*w) = (d*w)^m - 1 := mul_geom_sum (d*w) m
  have hb : (w - 1) * P m w = w^m - 1 := mul_geom_sum w m
  have hc : (d*w)^m * y^m = x^m * w^m := by
    rw [← mul_pow, mul_right_comm d w, hd, mul_pow]
  rw [pEnd]
  linear_combination hc - P m y * ha - P m w * hrel - x^m * hb

private lemma pairLog (m : ℕ) (hm : 2 ≤ m) (x y g : ℝ)
    (hg : 0 < g) (hy : 0 < y) (hxy : y < x)
    (ha : g^(m+1) = x^m * y) (hc : g^(m+1) ≠ 1) :
    (m : ℝ) * (log ((P (m+1) x - (1 - g^(m+1))) / (g * P (m+1) x)) / (1 - g^(m+1))) +
      log ((P (m+1) y - (1 - g^(m+1))) / (g * P (m+1) y)) / (1 - g^(m+1)) < 0 := by
  have hx := hy.trans hxy
  let d := x / y
  let N := P (m+1) x - (1 - g^(m+1))
  let w := y * P (m+1) x / N
  let A := N / (g * P (m+1) x)
  let B := (P (m+1) y - (1 - g^(m+1))) / (g * P (m+1) y)
  have hd : d * y = x := div_mul_cancel₀ x hy.ne'
  have hd1 : 1 < d := (one_lt_div hy).mpr hxy
  have hpmx : 0 < P m x := sum_pos (fun i _ => pow_pos hx i) (nonempty_range_iff.mpr (by omega))
  have hpmy : 0 < P m y := sum_pos (fun i _ => pow_pos hy i) (nonempty_range_iff.mpr (by omega))
  have hpx := pPos m x hx
  have hpy := pPos m y hy
  have hN : 0 < N := by
    unfold N
    rw [pStart]
    linarith only [mul_pos hx hpmx, pow_pos hg (m+1)]
  have hw : w * N = y * P (m+1) x := div_mul_cancel₀ _ hN.ne'
  have hw0 : 0 < w := by unfold w; positivity
  have hw1 : 1 < d * w := by
    apply (mul_lt_mul_iff_left₀ hN).mp
    rw [one_mul, mul_assoc, hw, ← mul_assoc d, hd, pEnd]
    unfold N
    rw [pStart, ha]
    linarith only [mul_lt_mul_of_pos_left hxy (pow_pos hx m)]
  have hyN : P (m+1) y - (1 - g^(m+1)) = y * (P m y + x^m) := by
    rw [pStart, ha]
    ring
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; rw [hyN]; positivity
  have hAx : (d*w) * A = x/g := by
    unfold A
    rw [← mul_div_assoc, mul_assoc, hw, ← mul_assoc, hd]
    field_simp
  have hAB : ((d*w)^m * P (m+1) y) * (A^m * B) = P m y + x^m := by
    rw [mul_mul_mul_comm, ← mul_pow, hAx, div_pow]
    unfold B
    rw [hyN]
    field_simp
    rw [← pow_succ, ha]
  have hdiff := pairDiff m x y d w hy hd (by rw [← ha]; exact hw)
  have hz : 0 < (d*w)^m * P (m+1) y := by
    have : 0 < d := by linarith
    positivity
  change (m : ℝ) * (log A / (1 - g^(m+1))) + log B / (1 - g^(m+1)) < 0
  rw [← mul_div_assoc, ← add_div, ← log_pow, ← log_mul (pow_pos hA m).ne' hB.ne']
  rcases hc.lt_or_gt with hlt | hgt
  · have hyw : y < w := by
      apply (mul_lt_mul_iff_left₀ hN).mp
      rw [hw]
      exact mul_lt_mul_of_pos_left (sub_lt_self _ (sub_pos.mpr hlt)) hy
    have hv := pCross d y w hd1 hy hyw m hm
    rw [hd] at hv
    have he : A^m * B < 1 := by
      apply (mul_lt_mul_iff_right₀ hz).mp
      rw [hAB, mul_one, ← sub_pos, hdiff]
      exact mul_pos (sub_pos.mpr hw1) (sub_pos.mpr hv)
    exact div_neg_of_neg_of_pos (log_neg (mul_pos (pow_pos hA m) hB) he) (sub_pos.mpr hlt)
  · have hwy : w < y := by
      apply (mul_lt_mul_iff_left₀ hN).mp
      rw [hw]
      apply mul_lt_mul_of_pos_left _ hy
      unfold N
      linarith only [hgt]
    have hv := pCross d w y hd1 hw0 hwy m hm
    rw [hd] at hv
    have he : 1 < A^m * B := by
      apply (mul_lt_mul_iff_right₀ hz).mp
      rw [hAB, mul_one, ← sub_neg, hdiff]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hw1) (sub_neg.mpr hv)
    exact div_neg_of_pos_of_neg (log_pos he) (sub_neg.mpr hgt)

/-- Comparison at the multiplicity m. We use the reciprocal of θ from the
Shimizu–Tokushige reduction. For unit product we can apply the strict
geometric-sum chord twice, bypassing the divided-difference limit. -/
theorem pair (m : ℕ) (hm : 2 ≤ m) (g u : ℝ) (hg : 0 < g) (hu : 0 < u) :
    (m : ℝ) * h (m+1) g u + h (m+1) g (-(m : ℝ) * u) < 0 := by
  have ha : g^(m+1) = (g * exp u)^m * (g * exp (-(m : ℝ) * u)) := by
    rw [pow_succ, mul_pow, neg_mul, exp_neg, exp_nat_mul]
    field_simp
  have hy := mul_pos hg (exp_pos (-(m : ℝ) * u))
  by_cases hc : g^(m+1) = 1
  · have hg1 : g = 1 := by
      rcases lt_trichotomy g 1 with hlt | he | hgt
      · exact False.elim ((pow_lt_one₀ hg.le hlt (Nat.succ_ne_zero m)).ne hc)
      · exact he
      · exact False.elim ((one_lt_pow₀ hgt (Nat.succ_ne_zero m)).ne' hc)
    simp only [h, ite_eq_left hc, Nat.cast_add, Nat.cast_one]
    exact pairUnit m hm _ _ (by simpa [hg1] using one_lt_exp_iff.mpr hu) hy (ha.symm.trans hc)
  · simp only [h, ite_eq_right hc]
    refine pairLog m hm _ _ g hg hy ?_ ha hc
    apply mul_lt_mul_of_pos_left _ hg
    rw [exp_lt_exp, neg_mul]
    exact lt_of_le_of_lt (neg_nonpos.mpr (by positivity)) hu

end KKT
