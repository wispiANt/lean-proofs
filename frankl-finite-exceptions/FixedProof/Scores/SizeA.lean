module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Slice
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
public import Joined.LastTools.Moments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! Lemma 44, analytic part: one rank. The ratio of two layer weights against the increment of `P ψ(j/P) + (h/v) j (j+1)`. -/
open Finset

namespace Last.Sc

/-- `φ(x) = e^{-λ x²/2}` -/
noncomputable def phi (lam x : ℝ) : ℝ := Real.exp (-(lam * x ^ 2 / 2))
/-- `ψ(x) = ∫₀ˣ φ` -/
noncomputable def psi (lam x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, phi lam s

theorem phi_cont (lam : ℝ) : Continuous (phi lam) := by unfold phi; fun_prop
theorem psi_deriv (lam x : ℝ) : HasDerivAt (psi lam) (phi lam x) x :=
  intervalIntegral.integral_hasDerivAt_right ((phi_cont lam).intervalIntegrable _ _)
    ((phi_cont lam).stronglyMeasurableAtFilter _ _) (phi_cont lam).continuousAt
theorem psi_zero (lam : ℝ) : psi lam 0 = 0 := intervalIntegral.integral_same

theorem exp_neg_lip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (le_of_not_ge h)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.add_one_le_exp (-(b - a))
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h5 := Real.exp_pos (-a)
  rw [h2]; nlinarith

theorem phi_lip {lam : ℝ} (hl : 0 ≤ lam) {x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) : |phi lam x - phi lam y| ≤ lam * R * |x - y| := by
  unfold phi
  refine (exp_neg_lip (by positivity) (by positivity)).trans ?_
  rw [show lam * x ^ 2 / 2 - lam * y ^ 2 / 2 = lam * ((x + y) / 2) * (x - y) by ring, abs_mul, abs_mul, abs_of_nonneg hl]
  have : |(x + y) / 2| ≤ R := by rw [abs_le] at *; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  gcongr

/-- a step of `P ψ(·/P)` -/
theorem psi_step {lam P : ℝ} (hl : 0 ≤ lam) (hP : 0 < P) {j i : ℝ} (hj : |j| ≤ i) (hi : 1 ≤ i) :
    |P * psi lam (j / P) - P * psi lam ((j - 1) / P) - phi lam (j / P)| ≤ 2 * lam * i / P ^ 2 := by
  have hlt : (j - 1) / P < j / P := by gcongr; linarith
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := exists_hasDerivAt_eq_slope (psi lam) (phi lam) hlt
    (fun x _ => (psi_deriv lam x).continuousAt.continuousWithinAt) fun x _ => psi_deriv lam x
  have e : P * psi lam (j / P) - P * psi lam ((j - 1) / P) = phi lam s := by
    rw [hs, show j / P - (j - 1) / P = 1 / P by ring]; field_simp
  rw [e]
  rw [div_lt_iff₀ hP] at hs1; rw [lt_div_iff₀ hP] at hs2
  rw [abs_le] at hj
  have a1 : |s| ≤ 2 * i / P := by rw [abs_le, le_div_iff₀ hP, ← neg_div, div_le_iff₀ hP]; constructor <;> linarith [hj.1, hj.2]
  have a2 : |j / P| ≤ 2 * i / P := by
    rw [abs_div, abs_of_pos hP]; gcongr; rw [abs_le]; constructor <;> linarith [hj.1, hj.2]
  have a3 : |s - j / P| ≤ 1 / P := by
    rw [abs_le]; constructor
    · rw [← neg_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ hP]; linarith
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hP]; linarith
  refine (phi_lip hl a1 a2).trans ?_
  calc _ ≤ lam * (2 * i / P) * (1 / P) := by gcongr
    _ = _ := by ring

theorem exp_quad (z : ℝ) : |Real.exp z - 1 - z| ≤ z ^ 2 * Real.exp |z| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (z : ℂ) 2
  have h1 : Complex.exp z - ∑ m ∈ range 2, (z : ℂ) ^ m / m.factorial = ((Real.exp z - 1 - z : ℝ) : ℂ) := by simp [sum_range_succ]; ring
  rw [h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- the exponential of drift, square term and error -/
theorem ratio_expand {x y e C : ℝ} (hy : 0 ≤ y) (h : |x| + |e| ≤ y + C) :
    |Real.exp (x - y + e) - Real.exp (-y) - x| ≤ |x| * y + |e| + 2 * Real.exp C * (x ^ 2 + e ^ 2) := by
  have h0 : Real.exp (x - y + e) - Real.exp (-y) - x =
      Real.exp (-y) * (Real.exp (x + e) - 1 - (x + e)) + Real.exp (-y) * e + x * (Real.exp (-y) - Real.exp (-0)) := by
    rw [show x - y + e = -y + (x + e) by ring, Real.exp_add]; simp; ring
  have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 := Real.exp_pos (-y)
  have h3 : |Real.exp (-y) * (Real.exp (x + e) - 1 - (x + e))| ≤ 2 * Real.exp C * (x ^ 2 + e ^ 2) := by
    rw [abs_mul, abs_of_pos h2]
    calc _ ≤ Real.exp (-y) * ((x + e) ^ 2 * Real.exp |x + e|) := by gcongr; exact exp_quad _
      _ = (x + e) ^ 2 * Real.exp (-y + |x + e|) := by rw [Real.exp_add]; ring
      _ ≤ (2 * (x ^ 2 + e ^ 2)) * Real.exp C := by
        have := abs_add_le x e
        gcongr
        · nlinarith [sq_nonneg (x - e)]
        · linarith
      _ = _ := by ring
  have h4 : |Real.exp (-y) * e| ≤ |e| := by
    rw [abs_mul, abs_of_pos h2]; exact mul_le_of_le_one_left (abs_nonneg _) h1
  have h5 : |x * (Real.exp (-y) - Real.exp (-0))| ≤ |x| * y := by
    rw [abs_mul]; gcongr
    have := exp_neg_lip hy le_rfl
    rwa [sub_zero, abs_of_nonneg hy] at this
  rw [h0]
  refine (abs_add_three _ _ _).trans ?_
  linarith

end Last.Sc
