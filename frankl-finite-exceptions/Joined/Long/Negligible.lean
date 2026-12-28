module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons

@[expose] public section

/-! Sequences of functions on finite spaces that are small in probability at a scale `S`, and
the passage to `L²` from bounded fourth moments. -/

open Finset Filter
open scoped Topology BigOperators

namespace WindowLong

variable {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] {S : ℕ → ℝ}

/-- `X = o(S)` in probability. -/
def Negligible (S : ℕ → ℝ) (X : (i : ℕ) → Ω i → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
    𝔼 o : Ω i, (if ε * S i < |X i o| then (1:ℝ) else 0) ≤ η

theorem Negligible.of_mean {X : (i : ℕ) → Ω i → ℝ} {δ : ℕ → ℝ} (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hδ : Tendsto δ atTop (𝓝 0)) (h : ∀ᶠ i in atTop, 𝔼 o, |X i o| ≤ δ i * S i) :
    Negligible S X := by
  intro ε hε η hη
  filter_upwards [hS, h, hδ.eventually (gt_mem_nhds (show 0 < ε * η by positivity))] with i h1 h2 h3
  have hS0 : 0 < S i := by linarith
  have hpt (o : Ω i) : (if ε * S i < |X i o| then (1:ℝ) else 0) ≤ 1 / (ε * S i) * |X i o| := by
    split_ifs with h
    · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
    · positivity
  refine (expect_le_expect fun o _ => hpt o).trans ?_
  rw [← mul_expect, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith only [h2, mul_le_mul_of_nonneg_right h3.le hS0.le]

theorem Negligible.add {X Y : (i : ℕ) → Ω i → ℝ} (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hX : Negligible S X) (hY : Negligible S Y) : Negligible S fun i o => X i o + Y i o := by
  intro ε hε η hη
  filter_upwards [hS, hX (ε/2) (by positivity) (η/2) (by positivity),
    hY (ε/2) (by positivity) (η/2) (by positivity)] with i h1 h2 h3
  refine (expect_le_expect (g := fun o => (if ε/2 * S i < |X i o| then (1:ℝ) else 0) +
    if ε/2 * S i < |Y i o| then (1:ℝ) else 0) fun o _ => ?_).trans ?_
  · have h4 := abs_add_le (X i o) (Y i o)
    split_ifs with a b c c <;> first | (exfalso; linarith) | norm_num
  · rw [expect_add_distrib]; linarith

theorem Negligible.neg {X : (i : ℕ) → Ω i → ℝ} (hX : Negligible S X) :
    Negligible S fun i o => -X i o := by
  intro ε hε η hη
  simpa only [abs_neg] using hX ε hε η hη

/-- A function with bounded fourth moment that is close to constants in probability is close to
them in `L²`. -/
theorem Negligible.square {Y : (i : ℕ) → Ω i → ℝ} {b : ℕ → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hS : ∀ᶠ i in atTop, 1 ≤ S i) (h4 : ∀ᶠ i in atTop, 𝔼 o, (Y i o)^4 ≤ (B * S i)^4)
    (h : Negligible S fun i o => Y i o - b i) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ i in atTop, 𝔼 o, (Y i o - b i)^2 ≤ η * (S i)^2 := by
  set θ := η / (3 * (656 * B^4)) with hθ
  have hθ0 : 0 < θ := by positivity
  filter_upwards [hS, h4, h 1 one_pos (1/4) (by norm_num),
    h (Real.sqrt (η/3)) (by positivity) (4 * θ * (η/3)) (by positivity)] with i h1 h2 h3 h5
  have hS0 : 0 < S i := by linarith
  -- the constant is `O(S)`
  have hb : |b i| ≤ 3 * B * S i := by
    by_contra hcon
    rw [not_le] at hcon
    have hpt (o : Ω i) : (1:ℝ) ≤ (if 1 * S i < |Y i o - b i| then (1:ℝ) else 0) +
        1 / (2 * B * S i)^4 * (Y i o)^4 := by
      split_ifs with h6
      · exact le_add_of_nonneg_right (by positivity)
      · rw [not_lt, one_mul] at h6
        have h7 : 2 * B * S i ≤ |Y i o| := by
          have := abs_sub_abs_le_abs_sub (b i) (Y i o)
          rw [abs_sub_comm] at this
          nlinarith only [this, h6, hcon, mul_le_mul_of_nonneg_right hB hS0.le]
        have h8 := pow_le_pow_left₀ (by positivity) h7 4
        rw [(show Even 4 by decide).pow_abs] at h8
        rw [zero_add, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        linarith
    have h6 := expect_le_expect (s := (univ : Finset (Ω i))) fun o _ => hpt o
    rw [expect_const univ_nonempty, expect_add_distrib, ← mul_expect] at h6
    have h7 : 1 / (2 * B * S i)^4 * 𝔼 o, (Y i o)^4 ≤ 1 / 16 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      refine h2.trans_eq (by ring)
    linarith
  have hb4 : (b i)^4 ≤ (3 * B * S i)^4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hb 4
    rwa [(show Even 4 by decide).pow_abs] at this
  have hY4 : 𝔼 o, (Y i o - b i)^4 ≤ 656 * B^4 * (S i)^4 := by
    have hpt (o : Ω i) : (Y i o - b i)^4 ≤ 8 * (Y i o)^4 + 8 * (b i)^4 := by
      have e1 : (Y i o - b i)^2 ≤ 2 * ((Y i o)^2 + (b i)^2) := by
        nlinarith only [sq_nonneg (Y i o + b i)]
      have e2 := pow_le_pow_left₀ (sq_nonneg _) e1 2
      nlinarith only [e2, sq_nonneg ((Y i o)^2 - (b i)^2)]
    refine (expect_le_expect fun o _ => hpt o).trans ?_
    rw [expect_add_distrib, ← mul_expect, expect_const univ_nonempty]
    nlinarith only [h2, hb4]
  have hpt (o : Ω i) : (Y i o - b i)^2 ≤ η/3 * (S i)^2 + θ / (S i)^2 * (Y i o - b i)^4 +
      (S i)^2 / (4 * θ) * (if Real.sqrt (η/3) * S i < |Y i o - b i| then (1:ℝ) else 0) := by
    set x := Y i o - b i
    split_ifs with h6
    · have h7 : θ / (S i)^2 * x^4 + (S i)^2 / (4 * θ) - x^2 =
          (θ / (S i)^2) * (x^2 - (S i)^2 / (2 * θ))^2 := by field_simp; ring
      have h8 : 0 ≤ (θ / (S i)^2) * (x^2 - (S i)^2 / (2 * θ))^2 := by positivity
      have h9 : 0 ≤ η/3 * (S i)^2 := by positivity
      linarith
    · rw [not_lt] at h6
      have h7 := pow_le_pow_left₀ (abs_nonneg _) h6 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h7
      have h8 : 0 ≤ θ / (S i)^2 * x^4 := by positivity
      linarith
  refine (expect_le_expect fun o _ => hpt o).trans ?_
  rw [expect_add_distrib, expect_add_distrib, expect_const univ_nonempty, ← mul_expect, ← mul_expect]
  have e1 : θ / (S i)^2 * 𝔼 o, (Y i o - b i)^4 ≤ η/3 * (S i)^2 := by
    refine (mul_le_mul_of_nonneg_left hY4 (by positivity)).trans_eq ?_
    rw [hθ]; field_simp
  have e2 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (S i)^2 / (4 * θ) by positivity)
  have e3 : (S i)^2 / (4 * θ) * (4 * θ * (η/3)) = η/3 * (S i)^2 := by field_simp
  linarith

end WindowLong
