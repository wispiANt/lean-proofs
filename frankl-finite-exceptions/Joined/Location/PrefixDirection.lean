module

public import Mathlib.Tactic
public import Joined.Location.PrefixNormal

@[expose] public section

/-! The nested-prefix inner product in the score convention of `Window`. The bounds do not use a fixed value of r. -/

namespace Window.Location

open Finset

theorem prefix_coeff_cross_moment {n i j : ℕ} (hn : 0 < n) (hij : i ≤ j) (hj : j ≤ n) :
    (∑ k, prefixCoeff n i k * prefixCoeff n j k) = i * (1 - (j : ℝ) / n) := by
  classical
  let a := (i : ℝ) / n
  let b := (j : ℝ) / n
  have hCount (m : ℕ) (hm : m ≤ n) :
      (∑ k : Fin n, if k.val < m then (1 : ℝ) else 0) = m := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_initialSegment hm
  calc
    _ = ∑ k : Fin n, ((if k.val < i then (1 : ℝ) else 0) * (1 - b) -
          (if k.val < j then (1 : ℝ) else 0) * a + a * b) := by
      apply sum_congr rfl
      intro k _
      by_cases hi : k.val < i
      · simp [prefixCoeff, hi, hi.trans_le hij, a, b]
        ring
      · by_cases hj' : k.val < j
        · simp [prefixCoeff, hi, hj', a, b]; ring
        · simp [prefixCoeff, hi, hj', a, b]
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, hCount i (hij.trans hj),
        hCount j hj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [a, b]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      ring

/-- The correlation of centered prefix directions, squared. The expression
tracks relative widths even when both prefixes occupy a vanishing fraction. -/
theorem normalized_prefix_correlation_sq {n i j : ℕ} (hi : 0 < i)
    (hij : i ≤ j) (hj : j < n) :
    let V (m : ℕ) := (m : ℝ) * (1 - (m : ℝ) / n)
    ((∑ k, prefixCoeff n i k * prefixCoeff n j k) /
        (Real.sqrt (V i) * Real.sqrt (V j)))^2 =
      ((i : ℝ) * (1 - (j : ℝ) / n)) / (j * (1 - (i : ℝ) / n)) := by
  intro V
  have hn : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hi₁ : 0 < 1 - (i : ℝ) / n := sub_pos.mpr ((div_lt_one hn').2 (by exact_mod_cast hij.trans_lt hj))
  have hj₁ : 0 < 1 - (j : ℝ) / n := sub_pos.mpr ((div_lt_one hn').2 (by exact_mod_cast hj))
  dsimp [V]
  rw [prefix_coeff_cross_moment hn hij hj.le]
  simp only [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hi'.le hi₁.le), Real.sq_sqrt (mul_nonneg hj'.le hj₁.le)]
  field_simp [hi'.ne', hj'.ne', hi₁.ne', hj₁.ne']

/-- Exact width-ratio control for the squared distance between two nested
unit prefix directions. Multiplying the directions by √r and the sum by 1/r
gives the normalized score distance in §19.1(4). -/
theorem normalized_prefix_distance_sq {n i j : ℕ} (hi : 0 < i)
    (hij : i ≤ j) (hj : j < n) :
    let V (m : ℕ) := (m : ℝ) * (1 - (m : ℝ) / n)
    (∑ k, (prefixCoeff n i k / Real.sqrt (V i) -
      prefixCoeff n j k / Real.sqrt (V j))^2) ≤
      2 * ((1 - (i : ℝ) / j) / (1 - (i : ℝ) / n)) := by
  intro V
  have hn : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hji : 0 < j := hi.trans_le hij
  have hV (m : ℕ) (hm : 0 < m) (hmn : m < n) : 0 < V m :=
    mul_pos (by exact_mod_cast hm) (sub_pos.mpr ((div_lt_one hn').2 (by exact_mod_cast hmn)))
  have hiV := hV i hi (hij.trans_lt hj)
  have hjV := hV j hji hj
  let a (k : Fin n) := prefixCoeff n i k / Real.sqrt (V i)
  let b (k : Fin n) := prefixCoeff n j k / Real.sqrt (V j)
  have ha : ∑ k, (a k)^2 = 1 := by
    simp only [a, div_pow, ← sum_div, Real.sq_sqrt hiV.le,
      prefix_coeff_second_moment hn (hij.trans hj.le)]
    exact div_self hiV.ne'
  have hb : ∑ k, (b k)^2 = 1 := by
    simp only [b, div_pow, ← sum_div, Real.sq_sqrt hjV.le, prefix_coeff_second_moment hn hj.le]
    exact div_self hjV.ne'
  let corr := ∑ k, a k * b k
  have hc : corr = i * (1 - (j : ℝ) / n) / (Real.sqrt (V i) * Real.sqrt (V j)) := by
    simp only [corr, a, b, div_mul_div_comm, ← sum_div, prefix_coeff_cross_moment hn hij hj.le]
  have hc₀ : 0 ≤ corr := by
    rw [hc]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr ((div_le_one hn').2 (by exact_mod_cast hj.le)))) (by positivity)
  have hc₁ : corr ≤ 1 := by
    have h := sum_mul_sq_le_sq_mul_sq univ a b
    rw [ha, hb, one_mul] at h
    nlinarith only [show corr^2 ≤ 1 from h]
  have hcSq : corr^2 = (i : ℝ) * (1 - (j : ℝ) / n) / (j * (1 - (i : ℝ) / n)) := by
    calc
      corr^2 = ((∑ k, prefixCoeff n i k * prefixCoeff n j k) /
        (Real.sqrt (V i) * Real.sqrt (V j)))^2 := by
          rw [hc, prefix_coeff_cross_moment hn hij hj.le]
      _ = _ := normalized_prefix_correlation_sq hi hij hj
  have hexpand : (∑ k, (a k - b k)^2) = 2 * (1 - corr) := by
    calc
      _ = ∑ k, ((a k)^2 + (b k)^2 - 2 * (a k * b k)) := by
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ha, hb, corr]; ring
  change (∑ k, (a k - b k)^2) ≤ _
  rw [hexpand]
  calc
    _ ≤ 2 * (1 - corr^2) := by nlinarith only [mul_nonneg hc₀ (sub_nonneg.mpr hc₁)]
    _ = _ := by
      rw [hcSq]
      have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hji.ne'
      have hi' : 1 - (i : ℝ) / n ≠ 0 :=
        (sub_pos.mpr ((div_lt_one hn').2 (by exact_mod_cast hij.trans_lt hj))).ne'
      have hni : (n : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (hij.trans_lt hj).ne')
      field_simp [hj', hi', hn'.ne', hni]
      ring

end Window.Location
