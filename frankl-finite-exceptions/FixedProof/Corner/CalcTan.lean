module

import Mathlib.Analysis.Convex.Deriv
public import FixedProof.Corner.CalcG

@[expose] public section

/-! Concavity of `H` (`H'' ≤ 0` from `HF.near2`) and the supporting line of `H` along `y = z + H z`: `H_tan`. -/
open Finset
namespace Corner
variable {r : ℕ} {C₀ K E δ : ℝ} {P : Dat r}

namespace Fac
variable (F : Fac C₀ K E δ P)
include F

/-- `H'' ≤ 0` -/
theorem Hdd_nonpos (hE : E * P.et ≤ 1 / 2000) {s : ℕ} {D : ℝ} (h : W3 P (s + 1) D) {z : ℝ}
    (hz : |z - P.x (s + 1)| < 5 / 2 * P.et * P.t) : P.Hdd s D z ≤ 0 := by
  have n := abs_le.1 (F.hf h hz.le).near2
  have w0 := F.w0; have e0 := F.e0
  have r3 : (3:ℝ) ≤ r := F.r3
  set q : ℝ := 1 / (r:ℝ) with hq
  have q0 : 0 < q := by rw [hq]; positivity
  have q3 : q ≤ 1 / 3 := by rw [hq]; exact one_div_le_one_div_of_le (by norm_num) r3
  set a := P.al s with ha
  set b := P.be' s with hb
  have b0 : 0 ≤ b := by rw [hb, Dat.be']; positivity
  have s2 : (((s + 1 : ℕ) : ℝ)) ≤ 2 * P.w := by
    have := (abs_le.1 h.1).2
    have k1 := F.K1; have k2 := F.Ke
    have : P.et ≤ 1 / 4 := by nlinarith
    have : 3 * P.et * P.w ≤ P.w := by nlinarith
    linarith
  have s0 : (0:ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have a1 : 1 / (2 * P.w) ≤ a := by rw [ha, Dat.al]; exact one_div_le_one_div_of_le s0 s2
  have a0 : 0 ≤ 1 / (2 * P.w) := by positivity
  have ab : (1 / (2 * P.w)) ^ 2 ≤ (a + b) ^ 2 := by
    have : 1 / (2 * P.w) ≤ a + b := by linarith
    exact pow_le_pow_left₀ a0 this 2
  have e4 : (1 / (2 * P.w)) ^ 2 = 1 / 4 * (1 / P.w ^ 2) := by field_simp; ring
  rw [e4] at ab
  have u0 : 0 < 1 / P.w ^ 2 := by positivity
  set den := 6 * (q * (1 - q)) with hden
  have d0 : 0 < den := by rw [hden]; have : 0 < 1 - q := by linarith
                          positivity
  have d1 : den ≤ 3 / 2 := by rw [hden]; nlinarith [sq_nonneg (q - 1 / 2)]
  have num : 1 / 12 * (1 / P.w ^ 2) ≤ (1 - 2 * q) * (a + b) ^ 2 := by
    have : 1 / 3 ≤ 1 - 2 * q := by linarith
    have p : 0 ≤ (a + b) ^ 2 := sq_nonneg _
    nlinarith
  have X : 1 / 18 * (1 / P.w ^ 2) ≤ (1 - 2 * q) * (a + b) ^ 2 / den := by
    rw [le_div_iff₀ d0]
    have : 1 / 18 * (1 / P.w ^ 2) * den ≤ 1 / 18 * (1 / P.w ^ 2) * (3 / 2) := mul_le_mul_of_nonneg_left d1 (by positivity)
    linarith
  have hd : (1 - 2 * q) * (a + b) ^ 2 / (6 * (1 / r * (1 - 1 / r))) = (1 - 2 * q) * (a + b) ^ 2 / den := by
    rw [hden, hq]
  have Ee : E * (P.et * (1 / P.w ^ 2)) ≤ 1 / 2000 * (1 / P.w ^ 2) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hE u0.le
  rw [hd] at n
  linarith [n.2]

/-- `H` is concave on the ball of radius `5/2 η t` around `x_{s+1}` -/
theorem H_concave (hE : E * P.et ≤ 1 / 2000) {s : ℕ} {D : ℝ} (h : W3 P (s + 1) D) :
    ConcaveOn ℝ (Metric.ball (P.x (s + 1)) (5 / 2 * P.et * P.t)) (P.H s D) := by
  have mem : ∀ y ∈ Metric.ball (P.x (s + 1)) (5 / 2 * P.et * P.t), |y - P.x (s + 1)| < 5 / 2 * P.et * P.t := fun y hy => by
    rwa [Metric.mem_ball, Real.dist_eq] at hy
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_ball _ _) (f' := P.Hd s D) (f'' := P.Hdd s D)
    (fun y hy => (F.dH h (mem y hy)).1.continuousAt.continuousWithinAt) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
  · rw [interior_eq_iff_isOpen.2 Metric.isOpen_ball] at hy ⊢
    exact (F.dH h (mem y hy)).1.hasDerivWithinAt
  · rw [interior_eq_iff_isOpen.2 Metric.isOpen_ball] at hy ⊢
    exact (F.dH h (mem y hy)).2.1.hasDerivWithinAt
  · rw [interior_eq_iff_isOpen.2 Metric.isOpen_ball] at hy
    exact F.Hdd_nonpos hE h (mem y hy)

/-- the tangent line at `z₀` lies above `H` -/
theorem H_le_tan (hE : E * P.et ≤ 1 / 2000) {s : ℕ} {D : ℝ} (h : W3 P (s + 1) D) {z₀ z : ℝ}
    (h0 : |z₀ - P.x (s + 1)| < 5 / 2 * P.et * P.t) (h1 : |z - P.x (s + 1)| < 5 / 2 * P.et * P.t) :
    P.H s D z ≤ P.H s D z₀ + P.Hd s D z₀ * (z - z₀) := by
  have cc := F.H_concave hE h
  have m0 : z₀ ∈ Metric.ball (P.x (s + 1)) (5 / 2 * P.et * P.t) := by rw [Metric.mem_ball, Real.dist_eq]; exact h0
  have m1 : z ∈ Metric.ball (P.x (s + 1)) (5 / 2 * P.et * P.t) := by rw [Metric.mem_ball, Real.dist_eq]; exact h1
  have d := (F.dH h h0).1
  rcases lt_trichotomy z₀ z with lt | eq | gt
  · have := cc.slope_le_of_hasDerivAt m0 m1 lt d
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith
  · subst eq; simp
  · have := cc.le_slope_of_hasDerivAt m1 m0 gt d
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith

end Fac

/-- concavity of `H` as a function of `y = z + H z`: a supporting line at every radius -/
theorem H_tan (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r fun P => ∀ s D, P.Win s D → P.Win (s + 1) D → ∀ z₀, P.Rk s z₀ →
    ∃ sl : ℝ, |sl| ≤ C / P.w ∧ ∀ z, P.Rk s z →
      P.H s D z ≤ P.H s D z₀ + sl * ((z + P.H s D z) - (z₀ + P.H s D z₀)) + P.chi := by
  obtain ⟨C₀, K, E, -, -, hE, H⟩ := fac_ev r
  have p : 0 < 2000 * E := by positivity
  refine ⟨4, by norm_num, (H (min (1 / 2000) (1 / (2000 * E))) (by positivity)).imp fun P F s D hw _ z₀ hz₀ => ?_⟩
  have ed : P.et ≤ 1 / (2000 * E) := F.B.ed.trans (min_le_right _ _)
  have hE' : E * P.et ≤ 1 / 2000 := by
    rw [le_div_iff₀ p] at ed
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2000)]; linarith
  have w1 := F.win1 (min_le_left _ _) hw
  have z1 := F.rk (min_le_left _ _) hz₀
  have w0 := F.w0
  have ew := F.ew (min_le_left _ _)
  set d := P.Hd s D z₀ with hd
  have db : |d| ≤ 2 / P.w := (F.dH w1 z1).2.2
  have w100 : 100 ≤ P.w := by
    have : P.et ≤ 1 := F.B.ed.trans ((min_le_left _ _).trans (by norm_num))
    nlinarith
  have d2 : 2 / P.w ≤ 1 / 50 := by rw [div_le_div_iff₀ w0 (by norm_num)]; linarith
  have dd := abs_le.1 (db.trans d2)
  have d1 : 0 < 1 + d := by linarith
  refine ⟨d / (1 + d), ?_, fun z hz => ?_⟩
  · rw [abs_div, abs_of_pos d1, div_le_div_iff₀ d1 w0]
    have : 2 / P.w * P.w = 2 := by field_simp
    have e1 : |d| * P.w ≤ 2 := by
      calc |d| * P.w ≤ 2 / P.w * P.w := mul_le_mul_of_nonneg_right db w0.le
        _ = 2 := this
    linarith
  · have t := F.H_le_tan hE' w1 z1 (F.rk (min_le_left _ _) hz)
    rw [← hd] at t
    have ch : 0 ≤ P.chi := by rw [Dat.chi]; positivity
    have key : P.H s D z - P.H s D z₀ ≤ d / (1 + d) * ((z + P.H s D z) - (z₀ + P.H s D z₀)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ d1]
      nlinarith
    linarith
end Corner
