module

public import Joined.Long.StopScore
public import Joined.RoundingLinearMaximal

@[expose] public section

/-! A bound for all partial sums near the central size in one order, in mean square and in
terms of the energy. It is applied to the coefficients and to their centered squares. -/



open Finset Window WindowRanks
open scoped BigOperators

namespace WindowLong

/-- The prefix score, normalized so that it is a martingale. -/
noncomputable def scaledPrefix {n : ℕ} (c : Fin n → ℝ) (k t : ℕ) (o : Equiv.Perm (Fin n)) : ℝ :=
  (((n-k : ℕ) : ℝ)/((n-t : ℕ) : ℝ))*score c (orderedPrefix o t)

/-- The bound for all prefixes of size within `W` of `k`. -/
noncomputable def prefixMax {n : ℕ} (c : Fin n → ℝ) (k W : ℕ) (o : Equiv.Perm (Fin n)) : ℝ :=
  2 * (|score c (orderedPrefix o k)| +
    (range (2*W+1)).sup' nonempty_range_add_one fun j =>
      |scaledPrefix c k (k-W+j) o - scaledPrefix c k k o|)

theorem scaledPrefix_self {n k : ℕ} (hk : k < n) (c : Fin n → ℝ) (o : Equiv.Perm (Fin n)) :
    scaledPrefix c k k o = score c (orderedPrefix o k) := by
  unfold scaledPrefix
  rw [div_self (by exact_mod_cast (show n - k ≠ 0 by omega)), one_mul]

theorem prefixMax_nonneg {n : ℕ} (c : Fin n → ℝ) (k W : ℕ) (o : Equiv.Perm (Fin n)) :
    0 ≤ prefixMax c k W o := by
  have h := (abs_nonneg _).trans (le_sup' (fun j =>
    |scaledPrefix c k (k-W+j) o - scaledPrefix c k k o|) (mem_range.mpr (Nat.succ_pos (2*W))))
  unfold prefixMax
  have := abs_nonneg (score c (orderedPrefix o k))
  linarith

theorem prefix_le_max {n k W j : ℕ} (c : Fin n → ℝ) (h1 : j ≤ k + W) (h2 : k ≤ j + W)
    (hW : W ≤ k) (hn : (k + W) + (k + W) ≤ n) (hk : 0 < k) (o : Equiv.Perm (Fin n)) :
    |score c (orderedPrefix o j)| ≤ prefixMax c k W o := by
  have h := le_sup' (fun j => |scaledPrefix c k (k-W+j) o - scaledPrefix c k k o|)
    (mem_range.mpr (show j - (k - W) < 2 * W + 1 by omega))
  rw [show k - W + (j - (k - W)) = j by omega] at h
  have h3 := abs_sub_abs_le_abs_sub (scaledPrefix c k j o) (scaledPrefix c k k o)
  have h5 : |scaledPrefix c k k o| = |score c (orderedPrefix o k)| := by
    rw [scaledPrefix_self (by omega)]
  have hj : (0:ℝ) < ((n-j : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - j by omega)
  have hf : (1:ℝ)/2 ≤ ((n-k : ℕ) : ℝ)/((n-j : ℕ) : ℝ) := by
    rw [le_div_iff₀ hj]
    have : ((n-j : ℕ) : ℝ) ≤ 2 * ((n-k : ℕ) : ℝ) := by exact_mod_cast (show n-j ≤ 2*(n-k) by omega)
    linarith
  have h4 : 1/2 * |score c (orderedPrefix o j)| ≤ |scaledPrefix c k j o| := by
    unfold scaledPrefix
    rw [abs_mul, abs_of_nonneg (show 0 ≤ ((n-k : ℕ) : ℝ)/((n-j : ℕ) : ℝ) by positivity)]
    exact mul_le_mul_of_nonneg_right hf (abs_nonneg _)
  unfold prefixMax
  linarith

theorem prefixMax_moment {n k W : ℕ} (hk : 2 ≤ k - W) (hn : (k + W) + (k + W) ≤ n)
    {c : Fin n → ℝ} (hc : ∑ x, c x = 0) :
    𝔼 o : Equiv.Perm (Fin n), (prefixMax c k W o)^2 ≤ 4104 * ((k : ℝ) / n * ∑ x, (c x)^2) := by
  have h1 := prefix_energy (show 2 ≤ k by omega) (show k ≤ n by omega) hc
  have h2 := rounding_linear_prefix_maximal hk rfl hn c hc
  dsimp only at h2
  have hs : 0 ≤ ∑ x, (c x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hW : (W:ℝ) / n ≤ (k:ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show W ≤ k by omega)) (Nat.cast_nonneg _)
  have h2' : 512 * (W:ℝ) / n * ∑ x, (c x)^2 ≤ 512 * ((k:ℝ) / n * ∑ x, (c x)^2) := by
    rw [mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW hs) (by norm_num)
  have h3 : 𝔼 o : Equiv.Perm (Fin n), (prefixMax c k W o)^2 ≤ 𝔼 o : Equiv.Perm (Fin n),
      (8 * (score c (orderedPrefix o k))^2 + 8 * ((range (2*W+1)).sup' nonempty_range_add_one
        fun j => |scaledPrefix c k (k-W+j) o - scaledPrefix c k k o|)^2) :=
    expect_le_expect fun o _ => by
      unfold prefixMax
      nlinarith only [sq_nonneg (|score c (orderedPrefix o k)| -
        (range (2*W+1)).sup' nonempty_range_add_one fun j =>
          |scaledPrefix c k (k-W+j) o - scaledPrefix c k k o|), sq_abs (score c (orderedPrefix o k))]
  rw [expect_add_distrib, ← mul_expect, ← mul_expect] at h3
  have h4 := h2.trans h2'
  change (𝔼 o : Equiv.Perm (Fin n), ((range (2*W+1)).sup' nonempty_range_add_one fun j =>
    |scaledPrefix c k (k-W+j) o - scaledPrefix c k k o|)^2) ≤ _ at h4
  linarith

/-- The centered squares. -/
noncomputable def centeredSquare {n : ℕ} (c : Fin n → ℝ) (x : Fin n) : ℝ := (c x)^2 - meanSquare c

theorem centeredSquare_sum {n : ℕ} (hn : 0 < n) (c : Fin n → ℝ) : ∑ x, centeredSquare c x = 0 := by
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold centeredSquare meanSquare
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem centeredSquare_energy {n : ℕ} (hn : 0 < n) {c : Fin n → ℝ} {C : ℝ} (hC : ∀ x, |c x| ≤ C) :
    ∑ x, (centeredSquare c x)^2 ≤ C^2 * ∑ x, (c x)^2 := by
  have h0 : ∑ x, (c x)^2 = n * meanSquare c := by
    have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold meanSquare; field_simp
  have h1 : ∑ x, (centeredSquare c x)^2 = ∑ x, ((c x)^2)^2 - n * (meanSquare c)^2 := by
    have e (x) : (centeredSquare c x)^2 = ((c x)^2)^2 - 2 * meanSquare c * (c x)^2 +
      (meanSquare c)^2 := by unfold centeredSquare; ring
    simp only [e]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h0, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have h2 : ∑ x, ((c x)^2)^2 ≤ C^2 * ∑ x, (c x)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sq ((c x)^2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have h3 : 0 ≤ (n:ℝ) * (meanSquare c)^2 := by positivity
  linarith

end WindowLong
