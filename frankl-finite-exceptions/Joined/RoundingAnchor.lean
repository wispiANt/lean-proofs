module

public import Mathlib.Algebra.Order.Round
public import Joined.Rounding

@[expose] public section

open Finset

namespace WindowRanks

/-- Squared distance to the nearest integer, with either choice at a tie. -/
noncomputable def integerDistanceSq (x : ℝ) : ℝ := (x - (round x : ℤ))^2

/-- Anchor at a label with at most the average squared pairwise distance.
For a centered coefficient vector the common integer correction costs
at most a quadratic energy term divided by the number of labels. -/
theorem integer_distance_of_pair_distance {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → ℝ) (hc : ∑ i, c i = 0) :
    let m : ℝ := Fintype.card ι
    let E : ℝ := (∑ y, ∑ x, integerDistanceSq (c x - c y)) / m
    let Q := ∑ x, (c x)^2
    ∑ x, integerDistanceSq (c x) ≤ E + 64 * (Q + E)^2 / m := by
  classical
  dsimp only
  let m : ℝ := Fintype.card ι
  let e (y : ι) := ∑ x, integerDistanceSq (c x - c y)
  let E : ℝ := (∑ y, e y) / m
  let Q := ∑ x, (c x)^2
  have hm : 0 < m := by
    change (0 : ℝ) < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι)
  obtain ⟨y, _, hy⟩ := exists_min_image (univ : Finset ι) e univ_nonempty
  have hEy : e y ≤ E := by
    apply (le_div_iff₀ hm).mpr
    have := sum_le_sum (s := (univ : Finset ι)) hy
    simpa only [sum_const, nsmul_eq_mul, card_univ, mul_comm] using this
  let z (x : ι) := round (c x - c y)
  let f (x : ι) := c x - c y - (z x : ℝ)
  let μ : ℝ := (∑ x, (z x : ℝ)) / m
  let z' (x : ι) := z x - round μ
  let ν : ℝ := (∑ x, f x) / m
  have hf : ∑ x, (f x)^2 = e y := rfl
  have hmean : μ + ν = -c y := by
    have hsum : (∑ x, (z x : ℝ)) + ∑ x, f x = -m * c y := by
      rw [← sum_add_distrib]
      have heq (x : ι) : (z x : ℝ) + f x = c x - c y := by unfold f; ring
      simp_rw [heq, sum_sub_distrib, hc, sum_const, nsmul_eq_mul, card_univ]
      unfold m
      ring
    unfold μ ν
    rw [← add_div, hsum]
    field_simp [hm.ne']
  have hvar : ∑ x, (f x - ν)^2 ≤ e y := by
    have hsum : (∑ x, (f x - ν)^2) =
        (∑ x, (f x)^2) - 2 * ν * (∑ x, f x) + m * ν^2 := by
      have heq (x : ι) : (f x - ν)^2 = (f x)^2 - (2 * ν) * f x + ν^2 := by ring
      simp_rw [heq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      rfl
    have hv : (∑ x, f x) = ν * m := ((div_eq_iff hm.ne').mp (rfl : _ = ν))
    rw [hsum, hf, hv]
    nlinarith only [mul_nonneg hm.le (sq_nonneg ν)]
  have henergy : ∑ x, ((z x : ℝ) - μ)^2 ≤ 2 * (Q + e y) := by
    have he (x : ι) : (z x : ℝ) - μ = c x - (f x - ν) := by
      unfold f
      linarith only [hmean]
    have h (x : ι) : ((z x : ℝ) - μ)^2 ≤ 2 * (c x)^2 + 2 * (f x - ν)^2 := by
      rw [he]
      nlinarith only [sq_nonneg (c x + (f x - ν))]
    calc
      _ ≤ ∑ x, (2 * (c x)^2 + 2 * (f x - ν)^2) := sum_le_sum (fun i _ => h i)
      _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; unfold Q; linarith only [hvar]
  have hInt (x : ℤ) : |(x : ℝ)| ≤ (x : ℝ)^2 := by
    by_cases hx : x = 0
    · simp [hx]
    · have h₁ : (1 : ℝ) ≤ |(x : ℝ)| := by
        have h : (1 : ℤ) ≤ |x| := by
          rcases le_total 0 x with hp | hn
          · rw [abs_of_nonneg hp]; omega
          · rw [abs_of_nonpos hn]; omega
        exact_mod_cast h
      nlinarith only [mul_le_mul_of_nonneg_right h₁ (abs_nonneg (x : ℝ)), sq_abs (x : ℝ)]
  have hZ (x : ι) : ((z' x : ℤ) : ℝ)^2 ≤ 4 * ((z x : ℤ) - μ)^2 := by
    have hNearest := round_le μ (z x)
    have hsq : (μ - (round μ : ℤ))^2 ≤ (μ - (z x : ℤ))^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hNearest 2
    unfold z'
    push_cast
    nlinarith only [hsq, sq_nonneg ((z x : ℝ) - μ - (μ - (round μ : ℤ)))]
  have htot : |∑ x, (z' x : ℝ)| ≤ 8 * (Q + E) := by
    calc
      _ ≤ ∑ x, |(z' x : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, (z' x : ℝ)^2 := sum_le_sum fun x _ => hInt (z' x)
      _ ≤ ∑ x, 4 * ((z x : ℤ) - μ)^2 := sum_le_sum fun x _ => hZ x
      _ ≤ _ := by rw [← mul_sum]; linarith only [henergy, hEy]
  have htot' : (∑ x, (z' x : ℝ))^2 ≤ 64 * (Q + E)^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) htot 2
    rw [sq_abs] at this
    nlinarith only [this]
  have hanchor (x : ι) : c x = (z' x : ℝ) + f x + (c y + (round μ : ℤ)) := by
    unfold z' f
    push_cast
    ring
  change ∑ x, integerDistanceSq (c x) ≤ E + 64 * (Q + E)^2 / m
  calc
    _ ≤ ∑ x, (c x - (z' x : ℝ))^2 := by
      apply sum_le_sum
      intro x _
      simpa only [integerDistanceSq, sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) (round_le (c x) (z' x)) 2
    _ ≤ (∑ x, f x^2) + (∑ x, (z' x : ℝ))^2 / m :=
      rounding_centered_error c f z' (c y + (round μ : ℤ)) hc hanchor
    _ ≤ _ := by
      rw [hf]
      exact add_le_add hEy (div_le_div_of_nonneg_right htot' hm.le)

end WindowRanks
