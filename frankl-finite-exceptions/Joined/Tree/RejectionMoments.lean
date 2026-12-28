module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

/-- Weighted rejection-tail sum used in §26.2. The integer scale a can be
the ceiling of s. The power term is summed by a reciprocal telescope and
the B/j term retains precisely the factor n^(h-1). -/
theorem weighted_rejection_moment (a n h p : ℕ) (ha : 0 < a)
    (hh : 2 ≤ h) (hp : h + 1 ≤ p) (d : ℕ → ℝ) (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hunit : ∀ j, 1 ≤ j → j ≤ n → d j ≤ 1)
    (htail : ∀ j, 1 ≤ j → j ≤ n → d j ≤ C * ((a : ℝ) / j)^p + B / j) :
    (∑ i ∈ range n, ((i + 1 : ℕ) : ℝ)^(h - 1) * d (i + 1)) ≤
      (1 + C) * (a : ℝ)^h + B * (n : ℝ)^(h - 1) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hfirst (k : ℕ) (hka : k ≤ a) (hkn : k ≤ n) :
      (∑ i ∈ range k, ((i + 1 : ℕ) : ℝ)^(h - 1) * d (i + 1)) ≤ (a : ℝ)^h := by
    calc
      _ ≤ ∑ _i ∈ range k, (a : ℝ)^(h - 1) := by
        apply sum_le_sum
        intro i hi
        have hik := mem_range.mp hi
        have hia : ((i + 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast (show i + 1 ≤ a by omega)
        exact (mul_le_of_le_one_right (by positivity) (hunit _ (by omega) (by omega))).trans
          (pow_le_pow_left₀ (by positivity) hia _)
      _ = (k : ℝ) * (a : ℝ)^(h - 1) := by simp [nsmul_eq_mul]
      _ ≤ (a : ℝ) * (a : ℝ)^(h - 1) := mul_le_mul_of_nonneg_right (by exact_mod_cast hka) (by positivity)
      _ = (a : ℝ)^h := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]
  by_cases hna : n ≤ a
  · have hf := hfirst n hna le_rfl
    have hca : 0 ≤ C * (a : ℝ)^h := by positivity
    have hbn : 0 ≤ B * (n : ℝ)^(h - 1) := by positivity
    exact hf.trans (by linarith)
  · have han : a ≤ n := (not_le.mp hna).le
    let m := n - a
    let w (i : ℕ) := ((i + 1 : ℕ) : ℝ)^(h - 1) * d (i + 1)
    have hm : n = a + m := by dsimp [m]; omega
    have hs : ∑ i ∈ range n, w i =
        (∑ i ∈ range a, w i) + ∑ i ∈ range m, w (a + i) := by
      conv_lhs => rw [hm]
      exact sum_range_add _ _ _
    have htel (k : ℕ) : (∑ i ∈ range k,
        (1 / ((a : ℝ) + i) - 1 / ((a : ℝ) + i + 1))) = 1 / (a : ℝ) - 1 / ((a : ℝ) + k) := by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
    have hfinal : (∑ i ∈ range m, w (a + i)) ≤ C * (a : ℝ)^h + B * (n : ℝ)^(h - 1) := by
      have hpoint (i : ℕ) (hi : i ∈ range m) :
          w (a + i) ≤ C * (a : ℝ)^(h + 1) *
            (1 / ((a : ℝ) + i) - 1 / ((a : ℝ) + i + 1)) + B * (n : ℝ)^(h - 2) := by
        let j : ℝ := ((a + i + 1 : ℕ) : ℝ)
        have hij : a + i + 1 ≤ n := by have := mem_range.mp hi; omega
        have hjn : j ≤ n := by dsimp [j]; exact_mod_cast hij
        have hj : 0 < j := by dsimp [j]; positivity
        have hja : (a : ℝ) ≤ j := by dsimp [j]; exact_mod_cast (show a ≤ a+i+1 by omega)
        have hfrac : (a : ℝ) / j ≤ 1 := (div_le_one hj).mpr hja
        have he : j^(h - 1) * ((a : ℝ) / j)^(h + 1) = (a : ℝ)^(h + 1) / j^2 := by
          rw [div_pow, show h + 1 = h - 1 + 2 by omega, pow_add j]
          field_simp
        have hsmall : 1 / j^2 ≤ 1 / ((a : ℝ) + i) - 1 / ((a : ℝ) + i + 1) := by
          have hj' : j = (a : ℝ) + i + 1 := by push_cast [j]; ring
          rw [hj']
          have hp' : 0 < (a : ℝ) + i := by positivity
          field_simp
          nlinarith
        have hlinear : j^(h - 1) * (B / j) = B * j^(h - 2) := by
          rw [show h - 1 = h - 2 + 1 by omega, pow_succ]
          field_simp
        calc
          _ ≤ j^(h - 1) * (C * ((a : ℝ) / j)^p + B / j) :=
            mul_le_mul_of_nonneg_left (htail _ (by omega) hij) (by positivity)
          _ ≤ C * (j^(h - 1) * ((a : ℝ) / j)^(h + 1)) + j^(h - 1) * (B / j) := by
            rw [mul_add, mul_left_comm (j ^ (h - 1)) C]
            have hd := pow_le_pow_of_le_one (by positivity : 0 ≤ (a : ℝ) / j) hfrac hp
            exact add_le_add (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hd (by positivity)) hC) le_rfl
          _ ≤ _ := by
            rw [he, hlinear, div_eq_mul_inv, ← mul_assoc]
            exact add_le_add (mul_le_mul_of_nonneg_left (by simpa only [one_div] using hsmall) (by positivity))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj.le hjn _) hB)
      calc
        _ ≤ ∑ i ∈ range m, (C * (a : ℝ)^(h + 1) *
            (1 / ((a : ℝ) + i) - 1 / ((a : ℝ) + i + 1)) + B * (n : ℝ)^(h - 2)) :=
          sum_le_sum hpoint
        _ ≤ C * (a : ℝ)^(h + 1) * (1 / a) + (n : ℝ) * (B * (n : ℝ)^(h - 2)) := by
          rw [sum_add_distrib, ← mul_sum, htel, sum_const, nsmul_eq_mul, card_range]
          exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
            (mul_le_mul_of_nonneg_right (by dsimp [m]; exact_mod_cast Nat.sub_le n a) (by positivity))
        _ = _ := by
          rw [pow_succ (a : ℝ), show h - 1 = h - 2 + 1 by omega, pow_succ (n : ℝ)]
          field_simp
    change (∑ i ∈ range n, w i) ≤ _
    rw [hs]
    have h := add_le_add (hfirst a le_rfl han) hfinal
    linarith

end WindowTree
