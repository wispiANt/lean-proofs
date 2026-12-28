module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.BoundaryDensities
public import Joined.PositiveRankTail

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

/-- The local comparison recurrence followed by geometric halving
propagates the polynomial envelope to every natural cutoff. -/
theorem polynomial_tail_all_cutoffs (a : Parameters) (K : ℕ) (D : Family a.n)
    (hvalid : a.Valid) (hwidth : width a K ≤ a.n) (hmax : ShiftedMaximum a D)
    (s amplitude attenuation : ℝ) (power base endpoint : ℕ)
    (hs : 1 ≤ s) (hamp : 0 ≤ amplitude) (hatt : 0 ≤ attenuation)
    (hsmall : attenuation * (2 * (((a.r - 1)^2 : ℕ) : ℝ))^power ≤ 1)
    (hstart : ∀ L ≤ base, (Split.pure a K).upper D L ≤ amplitude / (1 + L / s)^power)
    (hcomparison : ∀ L, base < L → L ≤ endpoint →
      (Split.pure a K).upper D L ≤
        attenuation * (Split.pure a K).lowerMissing D (L / (a.r - 1)))
    (hwindow : 2 * (power : ℝ) ≤ s + endpoint)
    (hgeom : ∀ L, endpoint ≤ L →
      (Split.pure a K).upper D (L + 1) ≤ (Split.pure a K).upper D L / 2) :
    ∀ L : ℕ, (Split.pure a K).upper D L ≤ amplitude / (1 + L / s)^power := by
  have hw := polynomial_tail_maximum_window a K D hvalid hwidth hmax s amplitude
    attenuation power base endpoint hs hamp hatt hsmall hstart hcomparison
  intro L
  rcases le_total L endpoint with h | h
  · exact hw L h
  · exact polynomial_tail_after_window (fun L => (Split.pure a K).upper D L) s amplitude
      endpoint power (by linarith only [hs]) hamp hwindow (hw endpoint le_rfl) hgeom L h

/-- An integer exponent at least as large as the requested exponent
gives the real-power polynomial bound of §22.4. -/
theorem real_polynomial_of_natural (A s : ℝ) (u : ℕ → ℝ)
    (hA : 0 ≤ A) (hs : 0 < s) {p : ℝ} {n : ℕ} (hpn : p ≤ n)
    (hu : ∀ L : ℕ, u L ≤ A / (1 + L / s)^n) :
    ∀ L : ℕ, u L ≤ A * (1 + (L : ℝ) / s)^(-p) := by
  intro L
  let x : ℝ := 1 + (L : ℝ) / s
  have hx : 1 ≤ x := by unfold x; linarith [show 0 ≤ (L : ℝ) / s by positivity]
  have hh : -(n : ℝ) ≤ -p := neg_le_neg hpn
  have hmul := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hh) hA
  calc
    _ ≤ A / x^n := hu L
    _ = A * x^(-(n : ℝ)) := by
      rw [Real.rpow_neg (by linarith only [hx]), Real.rpow_natCast, div_eq_mul_inv]
    _ ≤ _ := hmul

/-- The pointwise acceptance estimate of §22.4 follows from the
polynomial upper tail and a lower bound for the local rank weights.
The denominator l/2 retained by the strict upper tail pays for a
factor at most three in the offset. -/
theorem accepted_density_from_polynomial {a : Parameters} (v : Split a) (D : Family a.n)
    (l : ℕ) (hl : 1 ≤ l) (hlg : l ≤ v.g)
    (w s A : ℝ) (hw : 0 < w) (hs : 1 ≤ s) (hA : 0 ≤ A)
    (p : ℝ) (hp : 0 < p)
    (hW : ∀ j ∈ Ioc ((l / 2 : ℕ) : ℤ) (l : ℤ), w ≤ v.W j)
    (haccept : ∀ j ∈ Ioc ((l / 2 : ℕ) : ℤ) (l : ℤ), v.p D l ≤ v.p D j)
    (hupper : v.upper D (l / 2) ≤ A * w * s * (1 + ((l / 2 : ℕ) : ℝ) / s)^(-p)) :
    v.p D l ≤ max 1 (2 * A * (3 : ℝ)^p) * (s / l)^p := by
  let q := ((l / 2 : ℕ) : ℝ)
  let n := ((l - l / 2 : ℕ) : ℝ)
  let C := max 1 (2 * A * (3 : ℝ)^p)
  have hs₀ : 0 < s := by linarith only [hs]
  have hL : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hN : (l : ℝ) ≤ 2 * n := by
    unfold n
    exact_mod_cast (show l ≤ 2 * (l - l / 2) by omega)
  have hP : 0 ≤ v.p D l := by unfold Split.p; positivity
  have hP₁ : v.p D l ≤ 1 := by
    unfold Split.p
    exact div_le_one_of_le₀ (by exact_mod_cast card_le_card inter_subset_left) (by positivity)
  have hq : 0 ≤ q := by unfold q; positivity
  have hcut : n * (w * v.p D l) ≤ A * w * s * (1 + q / s)^(-p) :=
    (accepted_rank_from_tail v D l hlg w hw.le hW haccept).trans hupper
  change v.p D l ≤ C * (s / l)^p
  by_cases HS : s ≤ (l : ℝ)
  · have hscale : (l : ℝ) / (3 * s) ≤ 1 + q / s := by
      apply le_of_mul_le_mul_right _ hs₀
      rw [add_mul, one_mul, div_mul_cancel₀ _ hs₀.ne']
      have hqL : (l : ℝ) ≤ 2 * q + 1 := by
        unfold q
        exact_mod_cast (show l ≤ 2 * (l / 2) + 1 by omega)
      linarith only [hqL, hs, hq,
        show (l : ℝ) / (3 * s) * s = (l : ℝ) / 3 by field_simp [hs₀.ne']]
    have hrpow : (1 + q / s)^(-p) ≤ (3 : ℝ)^p * (s / l)^p := by
      have hpos : 0 < (l : ℝ) / (3 * s) := by positivity
      calc
        _ ≤ ((l : ℝ) / (3 * s))^(-p) := Real.rpow_le_rpow_of_nonpos hpos hscale (neg_nonpos.mpr hp.le)
        _ = _ := by
          rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le, inv_div,
            show 3 * s / (l : ℝ) = 3 * (s / l) by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have hn_scale : s ≤ 2 * n := HS.trans hN
    have hbound : v.p D l ≤ 2 * A * (1 + q / s)^(-p) := by
      have hn₀ : 0 < n := by linarith only [hL, hN]
      have hmass := mul_le_mul_of_nonneg_right hn_scale
        (show 0 ≤ A * w * (1 + q / s)^(-p) by positivity)
      apply le_of_mul_le_mul_right _ (mul_pos hn₀ hw)
      nlinarith only [hcut, hmass,
        show v.p D l * (n * w) = n * (w * v.p D l) by ring,
        show 2 * A * (1 + q / s)^(-p) * (n * w) = 2 * n * (A * w * (1 + q / s)^(-p)) by ring,
        show A * w * s * (1 + q / s)^(-p) = s * (A * w * (1 + q / s)^(-p)) by ring]
    calc
      _ ≤ 2 * A * (1 + q / s)^(-p) := hbound
      _ ≤ 2 * A * ((3 : ℝ)^p * (s / l)^p) := mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = (2 * A * (3 : ℝ)^p) * (s / l)^p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hx : (1 : ℝ) ≤ s / l := (le_div_iff₀ hL).mpr (by linarith)
    have hpow : (1 : ℝ) ≤ (s / l)^p := Real.one_le_rpow hx hp.le
    calc
      _ ≤ 1 := hP₁
      _ ≤ (s / l)^p := hpow
      _ = 1 * (s / l)^p := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)


end WindowRanks
