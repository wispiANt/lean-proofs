module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Moments
public import Joined.LastTools.PosPart
public import Joined.LastTools.Slice
public import Joined.LastTools.SlicePair
public import Joined.LastTools.SteinPair
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import FixedProof.LastTools.Hyper
public import Joined.LastTools.SliceNormal
public import FixedProof.LastTools.GaussTail

@[expose] public section

/-!
# The hypergeometric law in the bulk: ratios of neighbouring atoms, the centre, the far tail
-/

open Finset

namespace LastTools

lemma exp_sub_sq_le {u : ℝ} (hu : 0 ≤ u) : Real.exp (u - u ^ 2) ≤ 1 + u := by
  have h := Real.add_one_le_exp (u ^ 2 - u)
  have h1 : (1 + u) * (u ^ 2 - u + 1) = 1 + u ^ 3 := by ring
  have h2 : 0 < u ^ 2 - u + 1 := by nlinarith [sq_nonneg (u - 1)]
  have h3 : Real.exp (u - u ^ 2) * Real.exp (u ^ 2 - u) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : Real.exp (u - u ^ 2) * (u ^ 2 - u + 1) ≤ (1 + u) * (u ^ 2 - u + 1) := by
    rw [h1]
    have := mul_le_mul_of_nonneg_left h (Real.exp_pos (u - u ^ 2)).le
    have : 0 ≤ u ^ 3 := by positivity
    linarith
  exact le_of_mul_le_mul_right h4 h2

lemma exp_neg_sq_le {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2) : Real.exp (-u - u ^ 2) ≤ 1 - u := by
  have h := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ u + u ^ 2)
  have h3 : Real.exp (-u - u ^ 2) * Real.exp (u + u ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h1 : 1 ≤ (1 - u) * Real.exp (u + u ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by linarith))
    have : 0 ≤ u ^ 2 * (1 / 2 - 1 / 2 * u - u ^ 2) := by
      refine mul_nonneg (sq_nonneg _) ?_; nlinarith
    have : 0 ≤ u ^ 4 * (1 - u) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h4 : Real.exp (-u - u ^ 2) * Real.exp (u + u ^ 2) ≤ (1 - u) * Real.exp (u + u ^ 2) := by
    rw [h3]; exact h1
  exact le_of_mul_le_mul_right h4 (Real.exp_pos _)

lemma err_arith {p1 p2 p3 p4 q1 q2 r3 r4 P Q : ℝ} (h3 : r3 ≤ P) (h4 : r4 ≤ P) (h1 : q1 ≤ Q)
    (h2 : q2 ≤ Q) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    -(p1 + p2 + (p3 + p4)) - (4 * P + 4 * Q) + (p3 + r3 + (p4 + r4)) ≤ -p1 - q1 + (-p2 - q2) := by
  linarith

/-- The parameters of a split in the bulk: `μ` bounds from below the densities of the four cells. -/
structure Bulk (μ : ℝ) (l s k : ℕ) : Prop where
  pos : 0 < μ
  le_one : μ ≤ 1
  one_le : 1 ≤ l
  hs : s ≤ l
  hk : k ≤ l
  a1 : μ * l ≤ ((l : ℝ) - s) * (k / l)
  a2 : μ * l ≤ (s : ℝ) * (1 - k / l)
  a3 : μ * l ≤ (s : ℝ) * (k / l)
  a4 : μ * l ≤ ((l : ℝ) - s) * (1 - k / l)
  dk : μ ≤ (k : ℝ) / l * (1 - k / l)
  ds : μ ≤ (s : ℝ) / l * (1 - s / l)

/-- The variance parameter `π(1-π)s(l-s)/l`, `π = k/l`. -/
noncomputable def bvar (l s k : ℕ) : ℝ := (k : ℝ) / l * (1 - k / l) * (s * (l - s) / l)

namespace Bulk

variable {μ : ℝ} {l s k : ℕ} (h : Bulk μ l s k)
include h

lemma l_pos : (0 : ℝ) < l := by exact_mod_cast h.one_le
lemma ml_pos : 0 < μ * l := mul_pos h.pos h.l_pos
lemma s_le : (s : ℝ) ≤ l := by exact_mod_cast h.hs
lemma pi_le : (k : ℝ) / l ≤ 1 := (div_le_one h.l_pos).2 (by exact_mod_cast h.hk)

lemma prod12 : ((l : ℝ) - s) * (k / l) * (s * (1 - k / l)) = bvar l s k * l := by
  have := h.l_pos; unfold bvar; field_simp
lemma prod34 : (s : ℝ) * (k / l) * ((l - s) * (1 - k / l)) = bvar l s k * l := by
  have := h.l_pos; unfold bvar; field_simp

lemma var_pos : 0 < bvar l s k := by
  have h1 := h.prod12
  have h2 := mul_pos (h.ml_pos.trans_le h.a1) (h.ml_pos.trans_le h.a2)
  rw [h1] at h2; exact pos_of_mul_pos_left h2 h.l_pos.le

lemma inv_sum : 1 / (((l : ℝ) - s) * (k / l)) + 1 / (s * (1 - k / l)) +
    (1 / ((s : ℝ) * (k / l)) + 1 / ((l - s) * (1 - k / l))) = 1 / bvar l s k := by
  have hl := h.l_pos
  have b1 := h.ml_pos.trans_le h.a1
  have b2 := h.ml_pos.trans_le h.a2
  have b3 := h.ml_pos.trans_le h.a3
  have b4 := h.ml_pos.trans_le h.a4
  have hv := h.var_pos
  have e1 : 1 / (((l : ℝ) - s) * (k / l)) + 1 / (s * (1 - k / l)) =
      (s * (1 - k / l) + ((l : ℝ) - s) * (k / l)) / (bvar l s k * l) := by
    rw [← h.prod12, one_div_add_one_div b1.ne' b2.ne']; ring
  have e2 : 1 / ((s : ℝ) * (k / l)) + 1 / ((l - s) * (1 - k / l)) =
      ((l - s) * (1 - k / l) + (s : ℝ) * (k / l)) / (bvar l s k * l) := by
    rw [← h.prod34, one_div_add_one_div b3.ne' b4.ne']; ring
  rw [e1, e2, ← add_div, show (s : ℝ) * (1 - k / l) + ((l : ℝ) - s) * (k / l) +
    ((l - s) * (1 - k / l) + (s : ℝ) * (k / l)) = l by ring]
  field_simp

lemma var_le : bvar l s k ≤ l := by
  have hl := h.l_pos
  have h1 := h.prod12
  have b2 := h.ml_pos.trans_le h.a2
  have c1 : ((l : ℝ) - s) * (k / l) ≤ l := by
    have := h.s_le
    calc _ ≤ ((l : ℝ) - s) * 1 := mul_le_mul_of_nonneg_left h.pi_le (by linarith)
      _ ≤ l := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have c2 : (s : ℝ) * (1 - k / l) ≤ l := by
    have h0 : (0 : ℝ) ≤ k / l := by positivity
    calc _ ≤ (s : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg s)
      _ ≤ l := by linarith [h.s_le]
  have := mul_le_mul c1 c2 b2.le hl.le
  rw [h1] at this
  exact le_of_mul_le_mul_right this hl

lemma le_var : μ * l / 4 ≤ bvar l s k := by
  have h0 := h.inv_sum
  have hm := h.ml_pos
  have hv := h.var_pos
  have i1 := one_div_le_one_div_of_le hm h.a1
  have i2 := one_div_le_one_div_of_le hm h.a2
  have i3 := one_div_le_one_div_of_le hm h.a3
  have i4 := one_div_le_one_div_of_le hm h.a4
  have : 1 / bvar l s k ≤ 4 * (1 / (μ * l)) := by rw [← h0]; linarith
  rw [mul_one_div, div_le_div_iff₀ hv hm] at this
  linarith

/-- The recurrence around the centre `sπ`. -/
lemma recur (a : ℕ) {x : ℝ} (hx : x = a - s * (k / l)) :
    hyp l k s (a + 1) * ((s * (k / l) + (x + 1)) * ((l - s) * (1 - k / l) + (x + 1))) =
      hyp l k s a * ((((l : ℝ) - s) * (k / l) - x) * (s * (1 - k / l) - x)) := by
  have hl := h.l_pos
  have e1 : (s : ℝ) * (k / l) + (x + 1) = a + 1 := by rw [hx]; ring
  have e2 : ((l : ℝ) - s) * (1 - k / l) + (x + 1) = l - k - s + a + 1 := by
    rw [hx]; field_simp; ring
  have e3 : ((l : ℝ) - s) * (k / l) - x = k - a := by rw [hx]; field_simp; ring
  have e4 : (s : ℝ) * (1 - k / l) - x = s - a := by rw [hx]; ring
  rw [e1, e2, e3, e4]; exact hyp_succ h.hk s a

lemma error_le {x : ℝ} (hx : 0 ≤ x) {A : ℝ} (hA : μ * l ≤ A) :
    ((x + 1) / A) ^ 2 ≤ 2 / μ ^ 2 * (1 + x ^ 2 / l) / l := by
  have hl := h.l_pos
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast h.one_le
  have hm := h.ml_pos
  have hμ := h.pos
  have hA0 : 0 < A := hm.trans_le hA
  calc ((x + 1) / A) ^ 2 ≤ ((x + 1) / (μ * l)) ^ 2 := by gcongr
    _ = (x + 1) ^ 2 / l * (1 / μ ^ 2 / l) := by field_simp
    _ ≤ (2 * (1 + x ^ 2 / l)) * (1 / μ ^ 2 / l) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ hl]
        have : 2 * (1 + x ^ 2 / l) * l = 2 * (l + x ^ 2) := by field_simp
        rw [this]; nlinarith [sq_nonneg (x - 1)]
    _ = _ := by ring

lemma err_low {x : ℝ} (hx : 0 ≤ x) {A : ℝ} (hA : μ * l ≤ A) :
    (x / A) ^ 2 ≤ 1 / μ ^ 2 * (x ^ 2 / l) / l ∧ 1 / A ≤ 1 / μ ^ 2 / l := by
  have hl := h.l_pos
  have hm := h.ml_pos
  have hμ := h.pos
  have hA0 : 0 < A := hm.trans_le hA
  constructor
  · calc _ ≤ (x / (μ * l)) ^ 2 := by gcongr
      _ = _ := by field_simp
  · calc _ ≤ 1 / (μ * l) := one_div_le_one_div_of_le hm hA
      _ ≤ 1 / (μ ^ 2 * l) := one_div_le_one_div_of_le (by positivity) (by
          have : μ ^ 2 ≤ μ := by nlinarith [h.le_one]
          gcongr)
      _ = _ := by field_simp

/-- Upper bound for the ratio of neighbouring atoms. -/
theorem ratio_le (a : ℕ) {x : ℝ} (hx : x = a - s * (k / l)) (hx0 : 0 ≤ x) :
    hyp l k s (a + 1) ≤
      Real.exp (-(x / bvar l s k) + 4 / μ ^ 2 * (1 + x ^ 2 / l) / l) * hyp l k s a := by
  have hl := h.l_pos
  have hrec := h.recur a hx
  set A1 := ((l : ℝ) - s) * (k / l) with hA1
  set A2 := (s : ℝ) * (1 - k / l) with hA2
  set A3 := (s : ℝ) * (k / l) with hA3
  set A4 := ((l : ℝ) - s) * (1 - k / l) with hA4
  have b1 : 0 < A1 := h.ml_pos.trans_le h.a1
  have b2 : 0 < A2 := h.ml_pos.trans_le h.a2
  have b3 : 0 < A3 := h.ml_pos.trans_le h.a3
  have b4 : 0 < A4 := h.ml_pos.trans_le h.a4
  have hp : 0 ≤ Real.exp (-(x / bvar l s k) + 4 / μ ^ 2 * (1 + x ^ 2 / l) / l) * hyp l k s a :=
    mul_nonneg (Real.exp_pos _).le (hyp_nonneg _ _ _ _)
  have hpos : 0 < (A3 + (x + 1)) * (A4 + (x + 1)) := by positivity
  -- outside the support the next atom vanishes
  by_cases hout : A1 - x < 0 ∨ A2 - x < 0
  · have hz : hyp l k s a = 0 := by
      have e3 : A1 - x = k - a := by rw [hx, hA1, hA3]; field_simp; ring
      have e4 : A2 - x = s - a := by rw [hx, hA2, hA3]; ring
      rcases hout with ho | ho
      · have : k < a := by rw [e3] at ho; exact_mod_cast (by linarith : (k : ℝ) < a)
        unfold hyp; rw [Nat.choose_eq_zero_of_lt this]; simp
      · have : s < a := by rw [e4] at ho; exact_mod_cast (by linarith : (s : ℝ) < a)
        exact hyp_eq_zero this
    rw [hz, zero_mul] at hrec
    rcases mul_eq_zero.1 hrec with h0 | h0
    · rw [h0]; exact hp
    · exact absurd h0 hpos.ne'
  rw [not_or, not_lt, not_lt] at hout
  have c1 : A1 - x ≤ A1 * Real.exp (-(x / A1)) := by
    have := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (x / A1)) b1.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ b1.ne'] at this
  have c2 : A2 - x ≤ A2 * Real.exp (-(x / A2)) := by
    have := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (x / A2)) b2.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ b2.ne'] at this
  have c3 : A3 * Real.exp ((x + 1) / A3 - ((x + 1) / A3) ^ 2) ≤ A3 + (x + 1) := by
    have := mul_le_mul_of_nonneg_left (exp_sub_sq_le (by positivity : 0 ≤ (x + 1) / A3)) b3.le
    rwa [mul_add, mul_one, mul_div_cancel₀ _ b3.ne'] at this
  have c4 : A4 * Real.exp ((x + 1) / A4 - ((x + 1) / A4) ^ 2) ≤ A4 + (x + 1) := by
    have := mul_le_mul_of_nonneg_left (exp_sub_sq_le (by positivity : 0 ≤ (x + 1) / A4)) b4.le
    rwa [mul_add, mul_one, mul_div_cancel₀ _ b4.ne'] at this
  have hP : A1 * A2 = A3 * A4 := h.prod12.trans h.prod34.symm
  have hE : -(x / A1) + -(x / A2) ≤ (-(x / bvar l s k) + 4 / μ ^ 2 * (1 + x ^ 2 / l) / l) +
      (((x + 1) / A3 - ((x + 1) / A3) ^ 2) + ((x + 1) / A4 - ((x + 1) / A4) ^ 2)) := by
    have e := h.inv_sum
    have e' : x / bvar l s k = x / A1 + x / A2 + (x / A3 + x / A4) := by
      rw [div_eq_mul_one_div, ← e]; ring
    have q3 := h.error_le hx0 h.a3
    have q4 := h.error_le hx0 h.a4
    have r3 : x / A3 ≤ (x + 1) / A3 := div_le_div_of_nonneg_right (by linarith) b3.le
    have r4 : x / A4 ≤ (x + 1) / A4 := div_le_div_of_nonneg_right (by linarith) b4.le
    have : 4 / μ ^ 2 * (1 + x ^ 2 / l) / l = 2 / μ ^ 2 * (1 + x ^ 2 / l) / l +
      2 / μ ^ 2 * (1 + x ^ 2 / l) / l := by ring
    rw [e', this]; linarith
  have hE' := Real.exp_le_exp.2 hE
  rw [Real.exp_add, Real.exp_add (-(x / bvar l s k) + _), Real.exp_add ((x + 1) / A3 - _)] at hE'
  refine le_of_mul_le_mul_right ?_ hpos
  have hy := hyp_nonneg l k s a
  calc _ = hyp l k s a * ((A1 - x) * (A2 - x)) := hrec
    _ ≤ hyp l k s a * ((A1 * Real.exp (-(x / A1))) * (A2 * Real.exp (-(x / A2)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul c1 c2 hout.2 (by positivity)) hy
    _ = hyp l k s a * (A3 * A4) * (Real.exp (-(x / A1)) * Real.exp (-(x / A2))) := by
        rw [← hP]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE' (by positivity)
    _ = Real.exp (-(x / bvar l s k) + 4 / μ ^ 2 * (1 + x ^ 2 / l) / l) * hyp l k s a *
        ((A3 * Real.exp ((x + 1) / A3 - ((x + 1) / A3) ^ 2)) *
          (A4 * Real.exp ((x + 1) / A4 - ((x + 1) / A4) ^ 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul c3 c4 (by positivity) (by positivity)) hp

/-- Lower bound for the ratio of neighbouring atoms. -/
theorem le_ratio (a : ℕ) {x : ℝ} (hx : x = a - s * (k / l)) (hx0 : 0 ≤ x) (hx1 : x ≤ μ * l / 2) :
    Real.exp (-(x / bvar l s k) - 4 / μ ^ 2 * (1 + x ^ 2 / l) / l) * hyp l k s a ≤
      hyp l k s (a + 1) := by
  have hl := h.l_pos
  have hrec := h.recur a hx
  have hμ := h.pos
  set A1 := ((l : ℝ) - s) * (k / l) with hA1
  set A2 := (s : ℝ) * (1 - k / l) with hA2
  set A3 := (s : ℝ) * (k / l) with hA3
  set A4 := ((l : ℝ) - s) * (1 - k / l) with hA4
  have b1 : 0 < A1 := h.ml_pos.trans_le h.a1
  have b2 : 0 < A2 := h.ml_pos.trans_le h.a2
  have b3 : 0 < A3 := h.ml_pos.trans_le h.a3
  have b4 : 0 < A4 := h.ml_pos.trans_le h.a4
  have hpos : 0 < (A3 + (x + 1)) * (A4 + (x + 1)) := by positivity
  have u1 : x / A1 ≤ 1 / 2 := by rw [div_le_iff₀ b1]; linarith [h.a1]
  have u2 : x / A2 ≤ 1 / 2 := by rw [div_le_iff₀ b2]; linarith [h.a2]
  have c1 : A1 * Real.exp (-(x / A1) - (x / A1) ^ 2) ≤ A1 - x := by
    have := mul_le_mul_of_nonneg_left (exp_neg_sq_le (by positivity) u1) b1.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ b1.ne'] at this
  have c2 : A2 * Real.exp (-(x / A2) - (x / A2) ^ 2) ≤ A2 - x := by
    have := mul_le_mul_of_nonneg_left (exp_neg_sq_le (by positivity) u2) b2.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ b2.ne'] at this
  have c3 : A3 + (x + 1) ≤ A3 * Real.exp ((x + 1) / A3) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((x + 1) / A3)) b3.le
    rwa [mul_add, mul_one, mul_div_cancel₀ _ b3.ne', add_comm] at this
  have c4 : A4 + (x + 1) ≤ A4 * Real.exp ((x + 1) / A4) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((x + 1) / A4)) b4.le
    rwa [mul_add, mul_one, mul_div_cancel₀ _ b4.ne', add_comm] at this
  have hP : A1 * A2 = A3 * A4 := h.prod12.trans h.prod34.symm
  have hE : (-(x / bvar l s k) - 4 / μ ^ 2 * (1 + x ^ 2 / l) / l) + ((x + 1) / A3 + (x + 1) / A4) ≤
      (-(x / A1) - (x / A1) ^ 2) + (-(x / A2) - (x / A2) ^ 2) := by
    have e := h.inv_sum
    have e' : x / bvar l s k = x / A1 + x / A2 + (x / A3 + x / A4) := by
      rw [div_eq_mul_one_div, ← e]; ring
    have : 4 / μ ^ 2 * (1 + x ^ 2 / l) / l = 4 * (1 / μ ^ 2 / l) + 4 * (1 / μ ^ 2 * (x ^ 2 / l) / l) := by
      ring
    rw [e', this, add_div x, add_div x]
    exact err_arith (h.err_low hx0 h.a3).2 (h.err_low hx0 h.a4).2 (h.err_low hx0 h.a1).1
      (h.err_low hx0 h.a2).1 (by positivity) (by positivity)
  have hE' := Real.exp_le_exp.2 hE
  rw [Real.exp_add, Real.exp_add ((x + 1) / A3), Real.exp_add (-(x / A1) - _)] at hE'
  refine le_of_mul_le_mul_right ?_ hpos
  have hy := hyp_nonneg l k s a
  have hp : 0 ≤ Real.exp (-(x / bvar l s k) - 4 / μ ^ 2 * (1 + x ^ 2 / l) / l) * hyp l k s a :=
    mul_nonneg (Real.exp_pos _).le hy
  calc _ ≤ Real.exp (-(x / bvar l s k) - 4 / μ ^ 2 * (1 + x ^ 2 / l) / l) * hyp l k s a *
        ((A3 * Real.exp ((x + 1) / A3)) * (A4 * Real.exp ((x + 1) / A4))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul c3 c4 (by positivity) (by positivity)) hp
    _ = hyp l k s a * (A3 * A4) * (Real.exp (-(x / bvar l s k) - 4 / μ ^ 2 * (1 + x ^ 2 / l) / l) *
        (Real.exp ((x + 1) / A3) * Real.exp ((x + 1) / A4))) := by ring
    _ ≤ hyp l k s a * (A3 * A4) * (Real.exp (-(x / A1) - (x / A1) ^ 2) *
        Real.exp (-(x / A2) - (x / A2) ^ 2)) := mul_le_mul_of_nonneg_left hE' (by positivity)
    _ = hyp l k s a * ((A1 * Real.exp (-(x / A1) - (x / A1) ^ 2)) *
        (A2 * Real.exp (-(x / A2) - (x / A2) ^ 2))) := by rw [← hP]; ring
    _ ≤ hyp l k s a * ((A1 - x) * (A2 - x)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul c1 c2 (by positivity) ?_) hy
        have := h.a1; linarith
    _ = _ := hrec.symm

end Bulk

end LastTools
