module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Joined.TrialOrderLaw
public import Joined.TrialRankTails

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

private theorem cutoff_cube_step (i : ℤ) :
    abs (|(i : ℝ)| ^ 3 - |((i - 1 : ℤ) : ℝ)| ^ 3) ≤ 3 * (1 + (i.natAbs : ℝ)) ^ 2 := by
  let a := |(i : ℝ)|
  let b := |(i : ℝ) - 1|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hba : b ≤ 1 + a := by
    simpa only [b, a, abs_one, add_comm] using abs_sub (i : ℝ) 1
  have hab : |a - b| ≤ 1 := by
    dsimp only [a,b]
    have h := abs_abs_sub_abs_le_abs_sub (i : ℝ) ((i : ℝ) - 1)
    simpa [show (i : ℝ) - ((i : ℝ) - 1) = 1 by ring] using h
  have hpoly : 0 ≤ a ^ 2 + a * b + b ^ 2 := by positivity
  rw [Int.cast_sub, Int.cast_one, Nat.cast_natAbs, Int.cast_abs]
  change |a ^ 3 - b ^ 3| ≤ _
  rw [show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring,
    abs_mul, abs_of_nonneg hpoly]
  have ha1 : a ≤ 1 + a := by linarith
  calc
    _ ≤ 1 * (a ^ 2 + a * b + b ^ 2) := mul_le_mul_of_nonneg_right hab hpoly
    _ ≤ 1 * ((1 + a) ^ 2 + (1 + a) * (1 + a) + (1 + a) ^ 2) := by gcongr
    _ = _ := by ring

/-- A certified cutoff with the rank-tail bounds of §32.6 has third
absolute moment of order S³. The bound applies to any finite
nonnegative cutoff law, including a law formed from a decreasing
majorant of the trial probabilities. -/
theorem trial_cutoff_third_moment {Ω : Type*} (outcomes : Finset Ω)
    (m : Ω → ℝ) (T : Ω → ℤ) (lo hi : ℤ) (S A : ℝ) (q : ℤ → ℝ)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hS : 1 ≤ S) (hA : 1 ≤ A)
    (hm : ∀ x ∈ outcomes, 0 ≤ m x) (hT : ∀ x ∈ outcomes, T x ∈ Icc lo hi)
    (hq : ∀ i ∈ Ioc lo hi, 0 ≤ q i ∧ q i ≤ 1)
    (hM : ∀ i ∈ Ioc lo hi, q i ^ 4 * (i.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16)
    (htail : ∀ i ∈ Ioc lo hi, (∑ x ∈ outcomes, m x * |cutoffDifference (T x) i|) ≤ q i) :
    (∑ x ∈ outcomes, m x * |(T x : ℝ)| ^ 3) ≤ 192 * A * S ^ 3 := by
  let R := Ioc lo hi
  let w (i : ℤ) : ℝ := |(i : ℝ)| ^ 3
  let δ (i : ℤ) := w i - w (i - 1)
  let c (i : ℤ) := 3 * (1 + (i.natAbs : ℝ)) ^ 2
  have hδ (i : ℤ) : |δ i| ≤ c i := cutoff_cube_step i
  have hs (x : Ω) (hx : x ∈ outcomes) :
      w (T x) = ∑ i ∈ R, cutoffDifference (T x) i * δ i := by
    have ht := mem_Icc.mp (hT x hx)
    have he := trial_window_weight_telescope lo hi (T x) hlo hhi ht.1 ht.2 w
    simpa only [w, Int.cast_zero, abs_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), sub_zero] using he
  have hscale : (∑ i ∈ R, (1 + i.natAbs / S) ^ 2 * q i) ≤ 64 * A * S :=
    trial_rank_tail_sum R S A q hS hA hq hM 2 (by decide)
  have hS0 : 0 < S := by linarith
  calc
    _ ≤ ∑ x ∈ outcomes, ∑ i ∈ R, c i * (m x * |cutoffDifference (T x) i|) := by
      apply sum_le_sum
      intro x hx
      change m x * w (T x) ≤ _
      rw [hs x hx, mul_sum]
      apply sum_le_sum
      intro i _
      let e := cutoffDifference (T x) i
      calc
        m x * (e * δ i) ≤ m x * (|e| * |δ i|) := by
          rw [← abs_mul]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (hm x hx)
        _ ≤ m x * (|e| * c i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hδ i) (abs_nonneg _)) (hm x hx)
        _ = _ := by dsimp only [e]; ring
    _ = ∑ i ∈ R, c i * (∑ x ∈ outcomes, m x * |cutoffDifference (T x) i|) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ i ∈ R, c i * q i :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (htail i hi) (by dsimp [c]; positivity)
    _ ≤ ∑ i ∈ R, (3 * S ^ 2) * ((1 + i.natAbs / S) ^ 2 * q i) := by
      apply sum_le_sum
      intro i hi
      have he : 1 + (i.natAbs : ℝ) ≤ S + i.natAbs := add_le_add hS le_rfl
      calc
        _ ≤ (3 * (S + i.natAbs) ^ 2) * q i := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) (by norm_num))
            (hq i hi).1
        _ = _ := by field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hscale (by positivity)).trans_eq ?_
      ring

/-- The third moment yields the required real h-th moment of the
certified cutoff, including the range 2 < h < 3 used by the mergers. -/
theorem trial_cutoff_power_moment {Ω : Type*} (outcomes : Finset Ω)
    (m : Ω → ℝ) (T : Ω → ℤ) (S A h : ℝ)
    (hS : 0 ≤ S) (hA : 0 ≤ A) (hh0 : 0 ≤ h) (hh3 : h ≤ 3)
    (hm : ∀ x ∈ outcomes, 0 ≤ m x) (hunit : ∑ x ∈ outcomes, m x = 1)
    (hthird : (∑ x ∈ outcomes, m x * |(T x : ℝ)| ^ 3) ≤ 192 * A * S ^ 3) :
    (∑ x ∈ outcomes, m x * |(T x : ℝ)| ^ h) ≤ (192 * A) ^ (h / 3) * S ^ h := by
  have hp : 0 ≤ h / 3 := by positivity
  have h1 : h / 3 ≤ 1 := by linarith only [hh3]
  have hj := (Real.concaveOn_rpow hp h1).le_map_sum (t := outcomes) (w := m)
    (p := fun x => |(T x : ℝ)| ^ (3 : ℕ)) hm hunit
    (fun x _ => show 0 ≤ |(T x : ℝ)| ^ (3 : ℕ) by positivity)
  simp only [smul_eq_mul] at hj
  have he (y : ℝ) (hy : 0 ≤ y) : (y ^ (3 : ℕ)) ^ (h / 3) = y ^ h := by
    rw [show y ^ (3 : ℕ) = y ^ (3 : ℝ) from (Real.rpow_natCast y 3).symm,
      ← Real.rpow_mul hy, show 3 * (h / 3) = h by ring]
  simp_rw [he _ (abs_nonneg _)] at hj
  refine hj.trans ((Real.rpow_le_rpow (sum_nonneg fun x hx => mul_nonneg (hm x hx) (by positivity))
    hthird hp).trans_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), he S hS]

end Window.Pairs
