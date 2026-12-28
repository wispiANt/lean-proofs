module

import Mathlib.Analysis.Convex.Deriv
public import FixedProof.Corner.CalcW
public import FixedProof.Corner.CalcSolve
public import FixedProof.Corner.CalcTDef

@[expose] public section

/-! Lemma 10 (c), the chord `H_l(z)` in `l`: `chord`. With `Y(l) = z + (1 - l) H₀ - h l (1 - l)` the function
`G(l) = F_{s+1}(Y l) - Φ(l)`, `Φ(l) = F_s(z) - b(z) (F_s(z) - F_s(z - l))`, has `G(0) = 0`, `G(1) = O(χ W)` and
`G'' = O(η h W)`, because `λ v = 2 h`, `b(z) = q + O(h)` and `W_{s+1}(z) = (1 + O(η)) W_s(z)`. -/
open Finset
namespace Corner

/-- `f 0 = f 1 = 0` and `|f''| ≤ M` on `[0, L]`, `L ≥ 1`, give `|f x| ≤ M x |1 - x|` -/
theorem two_zeros' {f f1 f2 : ℝ → ℝ} {M L : ℝ} (hL : 1 ≤ L) (h1 : ∀ x ∈ Set.Icc (0:ℝ) L, HasDerivAt f (f1 x) x)
    (h2 : ∀ x ∈ Set.Icc (0:ℝ) L, HasDerivAt f1 (f2 x) x) (hM : ∀ x ∈ Set.Icc (0:ℝ) L, |f2 x| ≤ M) (f0 : f 0 = 0) (f1' : f 1 = 0) :
    ∀ x ∈ Set.Icc (0:ℝ) L, |f x| ≤ M * (x * |1 - x|) := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, by linarith⟩)
  have m0 : (0:ℝ) ∈ Set.Icc (0:ℝ) L := ⟨le_rfl, by linarith⟩
  have m1 : (1:ℝ) ∈ Set.Icc (0:ℝ) L := ⟨zero_le_one, hL⟩
  have key : ∀ (g g1 g2 : ℝ → ℝ), (∀ x ∈ Set.Icc (0:ℝ) L, HasDerivAt g (g1 x) x) → (∀ x ∈ Set.Icc (0:ℝ) L, HasDerivAt g1 (g2 x) x) →
      (∀ x ∈ Set.Icc (0:ℝ) L, |g2 x| ≤ M) → g 0 = 0 → g 1 = 0 → ∀ x ∈ Set.Icc (0:ℝ) L,
      (x ≤ 1 → g x ≤ M * (x * (1 - x))) ∧ (1 ≤ x → -(M * (x * (x - 1))) ≤ g x) := by
    intro g g1 g2 a1 a2 a3 a4 a5 x hx
    have cv : ConvexOn ℝ (Set.Icc 0 L) (fun x => g x + M * x ^ 2) := by
      refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 L) (f' := fun x => g1 x + M * (2 * x)) (f'' := fun x => g2 x + M * 2)
        (fun x hx => ((a1 x hx).continuousAt.add (by fun_prop)).continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      · refine HasDerivAt.hasDerivWithinAt (((a1 x (interior_subset hx)).fun_add ((hasDerivAt_pow 2 x).const_mul M)).congr_deriv ?_)
        norm_num
      · refine HasDerivAt.hasDerivWithinAt (((a2 x (interior_subset hx)).fun_add (((hasDerivAt_id x).const_mul 2).const_mul M)).congr_deriv ?_)
        norm_num
      · have := (abs_le.1 (a3 x (interior_subset hx))).1; linarith
    refine ⟨fun hx1 => ?_, fun hx1 => ?_⟩
    · have := cv.2 m0 m1 (sub_nonneg.2 hx1) hx.1 (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at this
      rw [a4, a5] at this
      nlinarith
    · have x0 : 0 < x := by linarith
      have := cv.2 m0 hx (sub_nonneg.2 ((div_le_one x0).2 hx1)) (by positivity : (0:ℝ) ≤ 1 / x) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add] at this
      rw [one_div_mul_cancel x0.ne', a4, a5] at this
      have e : 1 / x * (g x + M * x ^ 2) * x = g x + M * x ^ 2 := by field_simp
      have := mul_le_mul_of_nonneg_right this x0.le
      nlinarith
  intro x hx
  obtain ⟨u1, u2⟩ := key f f1 f2 h1 h2 hM f0 f1' x hx
  obtain ⟨v1, v2⟩ := key (fun x => -f x) (fun x => -f1 x) (fun x => -f2 x) (fun x hx => (h1 x hx).fun_neg) (fun x hx => (h2 x hx).fun_neg)
    (fun x hx => by rw [abs_neg]; exact hM x hx) (by simp [f0]) (by simp [f1']) x hx
  rcases le_total x 1 with h | h
  · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - x), abs_le]; constructor <;> linarith [u1 h, v1 h]
  · rw [abs_of_nonpos (by linarith : 1 - x ≤ 0), abs_le]
    have e : -(1 - x) = x - 1 := by ring
    rw [e]; constructor <;> linarith [u2 h, v2 h]

theorem F_sub_one {r : ℕ} (P : Dat r) (m : ℕ) (D z : ℝ) :
    P.F m D z - P.F m D (z - 1) = P.W m D z - P.W m D (z - (P.t + 1 : ℕ)) := by
  have a : P.F m D (z - 1) = ∑ l ∈ range (P.t + 1), P.W m D (z - (l + 1 : ℕ)) := sum_congr rfl fun l _ => by
    congr 1; push_cast; ring
  have b := Finset.sum_range_sub' (fun l : ℕ => P.W m D (z - l)) (P.t + 1)
  rw [a, Dat.F, ← sum_sub_distrib, b]
  simp

end Corner
