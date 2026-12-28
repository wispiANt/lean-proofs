module

public import Joined.Long.PartsGaussian

@[expose] public section

/-! One part of the conditional sample in §33.5: the population is the complement of a set `V`
of about `K` labels, and the sample has about `K` labels. The mean, the variance and the
error terms depend on `V` only through its score and its square sum. -/

open Finset Window
open scoped BigOperators

namespace WindowLong

/-- Sizes near `K` in a population of at least `9K` labels. -/
structure PartRoom (n K k p L : ℕ) : Prop where
  K_pos : 4 ≤ K
  large : 9 * K ≤ n
  small : 4 * L ≤ K
  sample : k ≤ K + L ∧ K ≤ k + L
  observed : p ≤ K + L ∧ K ≤ p + L

section
variable {n K k p L : ℕ}

theorem PartRoom.real (h : PartRoom n K k p L) : (4:ℝ) ≤ K ∧ 9 * (K:ℝ) ≤ n ∧ 4 * (L:ℝ) ≤ K ∧
    |(k:ℝ) - K| ≤ L ∧ |(p:ℝ) - K| ≤ L := by
  obtain ⟨h1, h2, h3, ⟨h4, h5⟩, h6, h7⟩ := h
  have g4 : (k:ℝ) ≤ K + L := by exact_mod_cast h4
  have g5 : (K:ℝ) ≤ k + L := by exact_mod_cast h5
  have g6 : (p:ℝ) ≤ K + L := by exact_mod_cast h6
  have g7 : (K:ℝ) ≤ p + L := by exact_mod_cast h7
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem fraction_error (h : PartRoom n K k p L) :
    |(k:ℝ) / ((n:ℝ) - p) - K / ((n:ℝ) - K)| ≤ L / K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.real
  obtain ⟨a1, a2⟩ := abs_le.mp h4
  obtain ⟨a3, a4⟩ := abs_le.mp h5
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have d1 : 0 < (n:ℝ) - p := by linarith
  have d2 : 0 < (n:ℝ) - K := by linarith
  rw [div_sub_div _ _ d1.ne' d2.ne', abs_div, abs_of_pos (mul_pos d1 d2),
    div_le_div_iff₀ (mul_pos d1 d2) (by linarith)]
  have e : |(k:ℝ) * (n - K) - (n - p) * K| ≤ 2 * L * n := by
    rw [show (k:ℝ) * (n - K) - (n - p) * K = (k - K) * (n - K) + K * (p - K) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos d2, abs_of_pos (show (0:ℝ) < K by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right h4 d2.le,
      mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ K by linarith), hL, h2, h1,
      mul_nonneg hL (show (0:ℝ) ≤ n by linarith)]
  have f1 : (n:ℝ) / 2 ≤ n - p := by linarith
  have f2 : 4 * (K:ℝ) ≤ n - K := by linarith
  have f3 : (n:ℝ) / 2 * (4 * K) ≤ (n - p) * (n - K) := mul_le_mul f1 f2 (by linarith) d1.le
  nlinarith only [mul_le_mul_of_nonneg_right e (show (0:ℝ) ≤ K by linarith),
    mul_le_mul_of_nonneg_left f3 hL]

/-- The central variance factor. -/
noncomputable def centralFactor (n K : ℕ) : ℝ := (K:ℝ) * ((n:ℝ) - 2 * K) / ((n:ℝ) - K)

theorem factor_error (h : PartRoom n K k p L) :
    |(k:ℝ) * ((n:ℝ) - p - k) / ((n:ℝ) - p - 1) - centralFactor n K| ≤ 3 * (L + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.real
  obtain ⟨a1, a2⟩ := abs_le.mp h4
  obtain ⟨a3, a4⟩ := abs_le.mp h5
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have d1 : 0 < (n:ℝ) - p - 1 := by linarith
  have d2 : 0 < (n:ℝ) - K := by linarith
  have e1 : (k:ℝ) * ((n:ℝ) - p - k) / ((n:ℝ) - p - 1) = k - k * ((k - 1) / ((n:ℝ) - p - 1)) := by
    field_simp; ring
  have e2 : centralFactor n K = K - K * (K / ((n:ℝ) - K)) := by
    unfold centralFactor; field_simp; ring
  have b1 : ((k:ℝ) - 1) / ((n:ℝ) - p - 1) ≤ 1 / 4 := by rw [div_le_iff₀ d1]; linarith
  have b0 : 0 ≤ ((k:ℝ) - 1) / ((n:ℝ) - p - 1) := div_nonneg (by linarith) d1.le
  have b2 : |((k:ℝ) - 1) / ((n:ℝ) - p - 1) - K / ((n:ℝ) - K)| ≤ (L + 1) / K := by
    rw [div_sub_div _ _ d1.ne' d2.ne', abs_div, abs_of_pos (mul_pos d1 d2),
      div_le_div_iff₀ (mul_pos d1 d2) (by linarith)]
    have e : |((k:ℝ) - 1) * (n - K) - (n - p - 1) * K| ≤ 2 * (L + 1) * n := by
      rw [show ((k:ℝ) - 1) * (n - K) - (n - p - 1) * K =
        (k - K) * (n - K) + K * (p - K) - (n - 2 * K) by ring]
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      rw [abs_mul, abs_mul, abs_of_pos d2, abs_of_pos (show (0:ℝ) < K by linarith),
        abs_of_pos (show (0:ℝ) < n - 2 * K by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_right h4 d2.le,
        mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ K by linarith), hL, h2, h1,
        mul_nonneg hL (show (0:ℝ) ≤ n by linarith)]
    have f1 : (n:ℝ) / 2 ≤ n - p - 1 := by linarith
    have f2 : 4 * (K:ℝ) ≤ n - K := by linarith
    have f3 : (n:ℝ) / 2 * (4 * K) ≤ (n - p - 1) * (n - K) := mul_le_mul f1 f2 (by linarith) d1.le
    nlinarith only [mul_le_mul_of_nonneg_right e (show (0:ℝ) ≤ K by linarith),
      mul_le_mul_of_nonneg_left f3 (show (0:ℝ) ≤ (L:ℝ) + 1 by linarith)]
  rw [e1, e2, show (k:ℝ) - k * ((k - 1) / ((n:ℝ) - p - 1)) - (K - K * (K / ((n:ℝ) - K))) =
    (k - K) * (1 - (k - 1) / ((n:ℝ) - p - 1)) -
      K * ((k - 1) / ((n:ℝ) - p - 1) - K / ((n:ℝ) - K)) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 - ((k:ℝ) - 1) / ((n:ℝ) - p - 1) by linarith),
    abs_of_pos (show (0:ℝ) < K by linarith)]
  have g1 : |(k:ℝ) - K| * (1 - (k - 1) / ((n:ℝ) - p - 1)) ≤ L := by
    refine (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans h4
  have g2 := mul_le_mul_of_nonneg_left b2 (show (0:ℝ) ≤ K by linarith)
  rw [mul_div_cancel₀ _ (show (K:ℝ) ≠ 0 by linarith)] at g2
  linarith

end
end WindowLong
