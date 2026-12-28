module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowLong

variable {Ω : Type*} (s : Finset Ω)

/-- Expectation under explicit weights. -/
def wsum (p f : Ω → ℝ) : ℝ := ∑ ω ∈ s, p ω * f ω

theorem wsum_mono {p f g : Ω → ℝ} (hp : ∀ ω ∈ s, 0 ≤ p ω) (h : ∀ ω ∈ s, f ω ≤ g ω) :
    wsum s p f ≤ wsum s p g :=
  sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (h ω hω) (hp ω hω)

theorem wsum_cauchy {p f g : Ω → ℝ} (hp : ∀ ω ∈ s, 0 ≤ p ω) :
    wsum s p (fun ω => |f ω| * |g ω|) ≤
      Real.sqrt (wsum s p fun ω => (f ω)^2) * Real.sqrt (wsum s p fun ω => (g ω)^2) := by
  unfold wsum
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun ω => Real.sqrt (p ω) * |f ω|)
    (fun ω => Real.sqrt (p ω) * |g ω|)
  have e (u : Ω → ℝ) : ∑ ω ∈ s, (Real.sqrt (p ω) * |u ω|)^2 = ∑ ω ∈ s, p ω * (u ω)^2 :=
    sum_congr rfl fun ω hω => by rw [mul_pow, Real.sq_sqrt (hp ω hω), sq_abs]
  rw [e f, e g] at h
  refine le_trans (le_of_eq (sum_congr rfl fun ω hω => ?_)) h
  calc _ = (Real.sqrt (p ω) * Real.sqrt (p ω)) * (|f ω| * |g ω|) := by
        rw [Real.mul_self_sqrt (hp ω hω)]
    _ = _ := by ring

/-- Increment control on the strip `|v - x| ≤ w`. It follows from local absolute
continuity in `x` with derivative at most `C |v - x|`, and it permits the kink of
`exp(-A |x|)` at zero. -/
def StripIncrement (F : ℝ → ℝ → ℝ) (C w : ℝ) : Prop :=
  ∀ v x x' : ℝ, |v - x| ≤ w → |v - x'| ≤ w →
    |F v x - F v x'| ≤ C * ((|v - x'| + |x - x'|) * |x - x'|)

/-- Restoring the full score. The second line is the tail term. It is supported
where the error leaves half of the strip. -/
theorem free_to_full {p v x x' Δ : Ω → ℝ} {F : ℝ → ℝ → ℝ} {C w P : ℝ}
    (hp : ∀ ω ∈ s, 0 ≤ p ω) (hC : 0 ≤ C) (hP : 0 < P) (hF : StripIncrement F C w)
    (hΔ : ∀ ω ∈ s, x ω - x' ω = Δ ω / P) :
    P * |wsum s p (fun ω => F (v ω) (x ω)) - wsum s p (fun ω => F (v ω) (x' ω))| ≤
      C * (Real.sqrt (wsum s p fun ω => (Δ ω)^2) *
          Real.sqrt (wsum s p fun ω => (v ω - x' ω)^2) + (wsum s p fun ω => (Δ ω)^2) / P) +
        P * wsum s p (fun ω => if |v ω - x' ω| ≤ w / 2 ∧ |Δ ω| ≤ w / 2 * P then 0
          else |F (v ω) (x ω)| + |F (v ω) (x' ω)|) := by
  set tail : Ω → ℝ := fun ω => if |v ω - x' ω| ≤ w / 2 ∧ |Δ ω| ≤ w / 2 * P then 0
    else |F (v ω) (x ω)| + |F (v ω) (x' ω)| with htail
  have hpt : ∀ ω ∈ s, |F (v ω) (x ω) - F (v ω) (x' ω)| ≤
      C / P * (|Δ ω| * |v ω - x' ω|) + C / P^2 * (Δ ω)^2 + tail ω := by
    intro ω hω
    by_cases h : |v ω - x' ω| ≤ w / 2 ∧ |Δ ω| ≤ w / 2 * P
    · have ht : tail ω = 0 := ite_eq_left h
      have hd : |x ω - x' ω| = |Δ ω| / P := by rw [hΔ ω hω, abs_div, abs_of_pos hP]
      have hd' : |x ω - x' ω| ≤ w / 2 := by rw [hd, div_le_iff₀ hP]; exact h.2
      have h1 : |v ω - x ω| ≤ w := by
        have : v ω - x ω = (v ω - x' ω) - (x ω - x' ω) := by ring
        rw [this]
        exact (abs_sub _ _).trans (by linarith [h.1])
      have h2 : |v ω - x' ω| ≤ w := by
        have := (abs_nonneg _).trans h.1
        linarith [h.1]
      refine (hF _ _ _ h1 h2).trans_eq ?_
      rw [hd, ht, ← sq_abs (Δ ω)]
      field_simp
      ring
    · have ht : tail ω = |F (v ω) (x ω)| + |F (v ω) (x' ω)| := ite_eq_right h
      rw [ht]
      have h0 : 0 ≤ C / P * (|Δ ω| * |v ω - x' ω|) + C / P^2 * (Δ ω)^2 := by positivity
      linarith [abs_sub (F (v ω) (x ω)) (F (v ω) (x' ω))]
  have hsum : |wsum s p (fun ω => F (v ω) (x ω)) - wsum s p (fun ω => F (v ω) (x' ω))| ≤
      C / P * wsum s p (fun ω => |Δ ω| * |v ω - x' ω|) +
        C / P^2 * wsum s p (fun ω => (Δ ω)^2) + wsum s p tail := by
    unfold wsum
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω hω => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp ω hω)]
    refine (mul_le_mul_of_nonneg_left (hpt ω hω) (hp ω hω)).trans_eq (by ring)
  have hc := wsum_cauchy s (f := Δ) (g := fun ω => v ω - x' ω) hp
  calc _ ≤ P * (C / P * (Real.sqrt (wsum s p fun ω => (Δ ω)^2) *
          Real.sqrt (wsum s p fun ω => (v ω - x' ω)^2)) +
        C / P^2 * wsum s p (fun ω => (Δ ω)^2) + wsum s p tail) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans ?_) hP.le
        gcongr
    _ = _ := by field_simp

/-- Returning to the uniform law with the likelihood `Λ` of the observed row. -/
theorem change_law {p ν Λ f : Ω → ℝ} (hν : ∀ ω ∈ s, 0 ≤ ν ω)
    (hΛ : ∀ ω ∈ s, p ω = Λ ω * ν ω) :
    |wsum s p f - wsum s ν f| ≤
      Real.sqrt (wsum s ν fun ω => (Λ ω - 1)^2) * Real.sqrt (wsum s ν fun ω => (f ω)^2) := by
  refine le_trans ?_ (wsum_cauchy s hν)
  unfold wsum
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω hω => ?_)
  rw [hΛ ω hω, show Λ ω * ν ω * f ω - ν ω * f ω = ν ω * ((Λ ω - 1) * f ω) by ring, abs_mul,
    abs_of_nonneg (hν ω hω), abs_mul]

/-- The general transfer of §33.1: tilted law and free score against the uniform
law and the full score. The three errors stay separate. -/
theorem score_conversion {p ν Λ v x x' Δ : Ω → ℝ} {F : ℝ → ℝ → ℝ} {C w P : ℝ}
    (hν : ∀ ω ∈ s, 0 ≤ ν ω) (hp : ∀ ω ∈ s, 0 ≤ p ω) (hΛ : ∀ ω ∈ s, p ω = Λ ω * ν ω)
    (hC : 0 ≤ C) (hP : 0 < P) (hF : StripIncrement F C w)
    (hΔ : ∀ ω ∈ s, x ω - x' ω = Δ ω / P) :
    P * |wsum s p (fun ω => F (v ω) (x ω)) - wsum s ν (fun ω => F (v ω) (x' ω))| ≤
      C * (Real.sqrt (wsum s p fun ω => (Δ ω)^2) *
          Real.sqrt (wsum s p fun ω => (v ω - x' ω)^2) + (wsum s p fun ω => (Δ ω)^2) / P) +
        P * wsum s p (fun ω => if |v ω - x' ω| ≤ w / 2 ∧ |Δ ω| ≤ w / 2 * P then 0
          else |F (v ω) (x ω)| + |F (v ω) (x' ω)|) +
      P * (Real.sqrt (wsum s ν fun ω => (Λ ω - 1)^2) *
        Real.sqrt (wsum s ν fun ω => (F (v ω) (x' ω))^2)) := by
  have h1 := free_to_full s hp hC hP hF hΔ (v := v)
  have h2 := mul_le_mul_of_nonneg_left (change_law s hν hΛ (f := fun ω => F (v ω) (x' ω))) hP.le
  have h3 := mul_le_mul_of_nonneg_left (abs_sub_le (wsum s p fun ω => F (v ω) (x ω))
    (wsum s p fun ω => F (v ω) (x' ω)) (wsum s ν fun ω => F (v ω) (x' ω))) hP.le
  linarith

/-- Restoring the full score in a linear term `T g(x)` costs `O(‖T‖ ‖Δ‖ / P)`. -/
theorem linear_restoration {p T x x' Δ : Ω → ℝ} {g : ℝ → ℝ} {C P : ℝ}
    (hp : ∀ ω ∈ s, 0 ≤ p ω) (hP : 0 < P) (hC : 0 ≤ C)
    (hg : ∀ u v : ℝ, |g u - g v| ≤ C * |u - v|) (hΔ : ∀ ω ∈ s, x ω - x' ω = Δ ω / P) :
    |wsum s p (fun ω => T ω * g (x ω)) - wsum s p (fun ω => T ω * g (x' ω))| ≤
      C / P * (Real.sqrt (wsum s p fun ω => (T ω)^2) *
        Real.sqrt (wsum s p fun ω => (Δ ω)^2)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wsum_cauchy s hp) (div_nonneg hC hP.le))
  unfold wsum
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω hω => ?_)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hp ω hω)]
  have h := hg (x ω) (x' ω)
  rw [hΔ ω hω, abs_div, abs_of_pos hP] at h
  calc _ ≤ p ω * (|T ω| * (C * (|Δ ω| / P))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (hp ω hω)
    _ = _ := by ring

/-- Exponential Markov for `Δ`. -/
theorem exponential_tail {p Δ : Ω → ℝ} {M y : ℝ} (hp : ∀ ω ∈ s, 0 ≤ p ω)
    (h₁ : wsum s p (fun ω => Real.exp (Δ ω)) ≤ Real.exp M)
    (h₂ : wsum s p (fun ω => Real.exp (-Δ ω)) ≤ Real.exp M) :
    wsum s p (fun ω => if y < |Δ ω| then 1 else 0) ≤ 2 * Real.exp (M - y) := by
  have hpt : ∀ ω ∈ s, (if y < |Δ ω| then (1 : ℝ) else 0) ≤
      Real.exp (-y) * Real.exp (Δ ω) + Real.exp (-y) * Real.exp (-Δ ω) := by
    intro ω _
    rw [← Real.exp_add, ← Real.exp_add]
    split
    · rename_i h
      rcases lt_abs.mp h with h | h
      · linarith [Real.one_le_exp (show 0 ≤ -y + Δ ω by linarith), Real.exp_pos (-y + -Δ ω)]
      · linarith [Real.one_le_exp (show 0 ≤ -y + -Δ ω by linarith), Real.exp_pos (-y + Δ ω)]
    · positivity
  refine (wsum_mono s hp hpt).trans ?_
  have e : wsum s p (fun ω => Real.exp (-y) * Real.exp (Δ ω) + Real.exp (-y) * Real.exp (-Δ ω)) =
      Real.exp (-y) * (wsum s p (fun ω => Real.exp (Δ ω)) +
        wsum s p fun ω => Real.exp (-Δ ω)) := by
    unfold wsum
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  rw [e]
  calc _ ≤ Real.exp (-y) * (Real.exp M + Real.exp M) := by gcongr
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

/-- The bounds `log E exp(±Δ) ≤ M` with `M ≥ 1` give `E Δ² ≤ 20 M²`. In §33.1 `M = O(B)`. -/
theorem second_moment_of_mgf {p Δ : Ω → ℝ} {M : ℝ} (hM : 1 ≤ M) (hp : ∀ ω ∈ s, 0 ≤ p ω)
    (hp₁ : ∑ ω ∈ s, p ω = 1) (h₁ : wsum s p (fun ω => Real.exp (Δ ω)) ≤ Real.exp M)
    (h₂ : wsum s p (fun ω => Real.exp (-Δ ω)) ≤ Real.exp M) :
    wsum s p (fun ω => (Δ ω)^2) ≤ 20 * M^2 := by
  have hpt : ∀ ω ∈ s, (Δ ω)^2 ≤ 4 * M^2 +
      8 * (Real.exp (-M) * Real.exp (Δ ω) + Real.exp (-M) * Real.exp (-Δ ω)) := by
    intro ω _
    rw [← Real.exp_add, ← Real.exp_add, ← sq_abs]
    have hpos₁ := Real.exp_pos (-M + Δ ω)
    have hpos₂ := Real.exp_pos (-M + -Δ ω)
    rcases le_or_gt |Δ ω| (2 * M) with h | h
    · have := pow_le_pow_left₀ (abs_nonneg _) h 2
      linarith [mul_pow 2 M 2]
    · have h3 : (|Δ ω| / 2)^2 / 2 ≤ Real.exp (|Δ ω| / 2) := by
        have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ |Δ ω| / 2 by positivity)
        have h0 := abs_nonneg (Δ ω)
        linarith
      have h4 : Real.exp (|Δ ω| / 2) ≤ Real.exp (-M + |Δ ω|) :=
        Real.exp_le_exp.mpr (by linarith)
      have h5 : Real.exp (-M + |Δ ω|) ≤ Real.exp (-M + Δ ω) + Real.exp (-M + -Δ ω) := by
        rcases abs_choice (Δ ω) with h | h <;> rw [h] <;> linarith
      have := sq_nonneg M
      nlinarith only [h3, h4, h5, this]
  refine (wsum_mono s hp hpt).trans ?_
  have e : wsum s p (fun ω => 4 * M^2 +
      8 * (Real.exp (-M) * Real.exp (Δ ω) + Real.exp (-M) * Real.exp (-Δ ω))) =
      4 * M^2 * (∑ ω ∈ s, p ω) + 8 * Real.exp (-M) * (wsum s p (fun ω => Real.exp (Δ ω)) +
        wsum s p fun ω => Real.exp (-Δ ω)) := by
    unfold wsum
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun ω _ => by ring
  rw [e, hp₁]
  have h6 : 8 * Real.exp (-M) * (wsum s p (fun ω => Real.exp (Δ ω)) +
      wsum s p fun ω => Real.exp (-Δ ω)) ≤ 8 * Real.exp (-M) * (Real.exp M + Real.exp M) := by
    gcongr
  have h7 : Real.exp (-M) * Real.exp M = 1 := by rw [← Real.exp_add]; simp
  nlinarith only [h6, h7, hM]

end WindowLong
