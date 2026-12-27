module
public import Mathlib

@[expose] public section

/-! Step 1: the partial-fraction expansion of `1 / sin ^ 2` on real arguments,
obtained by differentiating Mathlib's cotangent series `cot_series_rep'`
(Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent) termwise. -/

open Real Set Filter Topology

namespace FangHuang.SG.Int

theorem real_cot_series {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    π * Real.cot (π * u) = 1 / u + ∑' n : ℕ, (1 / (u - (n + 1)) + 1 / (u + (n + 1))) := by
  have hz : (u : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have : (n : ℝ) = u := by exact_mod_cast hn
    have a : (0:ℝ) < n := this ▸ h0
    have b : (n:ℝ) < 1 := this ▸ h1
    have a' : 0 < n := by exact_mod_cast a
    have b' : n < 1 := by exact_mod_cast b
    omega
  have h := cot_series_rep' hz
  apply Complex.ofReal_injective
  have e : (↑(π * Real.cot (π * u)) : ℂ) = π * Complex.cot (π * u) := by
    push_cast; rfl
  rw [e, eq_add_of_sub_eq' h]
  push_cast [Complex.ofReal_tsum]; rfl


lemma term_bound {b y : ℝ} (hb : b < 1) (hy0 : 0 < y) (hyb : y < b) (n : ℕ) :
    ‖-1 / (y - (n + 1)) ^ 2 + -1 / (y + (n + 1)) ^ 2‖ ≤ 2 / ((1 - b) ^ 2 * (n + 1) ^ 2) := by
  have hn : (0:ℝ) ≤ n := n.cast_nonneg
  have h1 : (1 - b) * (n + 1) ≤ (n + 1) - y := by nlinarith
  have hp : 0 < (1 - b) * (n + 1) := by positivity
  have e1 : (y - (n + 1)) ^ 2 = ((n + 1) - y) ^ 2 := by ring
  have a1 : 1 / (y - (n + 1)) ^ 2 ≤ 1 / ((1 - b) ^ 2 * (n + 1) ^ 2) := by
    rw [e1, show (1 - b) ^ 2 * ((n:ℝ) + 1) ^ 2 = ((1 - b) * (n + 1)) ^ 2 by ring]
    apply one_div_le_one_div_of_le (by positivity); gcongr
  have a2 : 1 / (y + (n + 1)) ^ 2 ≤ 1 / ((1 - b) ^ 2 * (n + 1) ^ 2) := by
    rw [show (1 - b) ^ 2 * ((n:ℝ) + 1) ^ 2 = ((1 - b) * (n + 1)) ^ 2 by ring]
    apply one_div_le_one_div_of_le (by positivity)
    have : (1 - b) * (n + 1) ≤ y + (n + 1) := by nlinarith
    gcongr
  rw [Real.norm_eq_abs, abs_le]
  have q1 : 0 ≤ 1 / (y - (n + 1)) ^ 2 := by positivity
  have q2 : 0 ≤ 1 / (y + (n + 1)) ^ 2 := by positivity
  have e2 : 2 / ((1 - b) ^ 2 * ((n:ℝ) + 1) ^ 2) = 1 / ((1 - b) ^ 2 * (n + 1) ^ 2) +
    1 / ((1 - b) ^ 2 * (n + 1) ^ 2) := by ring
  rw [e2]
  constructor
  · rw [neg_div, neg_div]; linarith
  · rw [neg_div, neg_div]; linarith

lemma summable_bound (b : ℝ) : Summable fun n : ℕ => 2 / ((1 - b) ^ 2 * ((n:ℝ) + 1) ^ 2) := by
  have : Summable fun n : ℕ => 1 / ((n:ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  convert this.mul_left (2 / (1 - b) ^ 2) using 1
  ext n; field_simp

lemma hasDerivAt_pi_cot {y : ℝ} (hs : Real.sin (π * y) ≠ 0) :
    HasDerivAt (fun z => π * Real.cot (π * z)) (-(π ^ 2 / Real.sin (π * y) ^ 2)) y := by
  have h := ((Real.hasDerivAt_cos (π * y)).div (Real.hasDerivAt_sin (π * y)) hs).comp y
    ((hasDerivAt_id y).const_mul π)
  have h2 := h.const_mul π
  have e : (fun z => π * Real.cot (π * z)) = fun z => π * ((fun x => Real.cos x / Real.sin x) ∘
      (fun z => π * id z)) z := by
    ext z; simp [Real.cot_eq_cos_div_sin]
  rw [e]
  convert h2 using 1
  · rfl
  have := Real.sin_sq_add_cos_sq (π * y)
  show _ = Real.pi * ((-Real.sin (Real.pi * y) * Real.sin (Real.pi * y) -
    Real.cos (Real.pi * y) * Real.cos (Real.pi * y)) / Real.sin (Real.pi * y) ^ 2 * (Real.pi * 1))
  rw [show -Real.sin (Real.pi * y) * Real.sin (Real.pi * y) - Real.cos (Real.pi * y) *
    Real.cos (Real.pi * y) = -1 by nlinarith]
  ring

theorem inv_sin_sq_series {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    HasSum (fun n : ℕ => -1 / (y - (n + 1)) ^ 2 + -1 / (y + (n + 1)) ^ 2)
      (-(π ^ 2 / Real.sin (π * y) ^ 2) + 1 / y ^ 2) := by
  set b := (1 + y) / 2
  have hb : b < 1 := by simp only [b]; linarith
  have hyb : y < b := by simp only [b]; linarith
  have hsum := summable_bound b
  have hne : ∀ z : ℝ, z ∈ Ioo 0 b → ∀ n : ℕ, z - (n + 1) ≠ 0 ∧ z + (n + 1) ≠ 0 := by
    intro z hz n
    have := n.cast_nonneg (α := ℝ)
    constructor <;> [skip; skip] <;> intro h <;> nlinarith [hz.1, hz.2]
  have hg : ∀ (n : ℕ) z, z ∈ Ioo 0 b → HasDerivAt (fun w : ℝ => 1 / (w - (n + 1)) + 1 / (w + (n + 1)))
      (-1 / (z - (n + 1)) ^ 2 + -1 / (z + (n + 1)) ^ 2) z := by
    intro n z hz
    obtain ⟨a1, a2⟩ := hne z hz n
    have d1 := ((hasDerivAt_id z).sub_const ((n:ℝ) + 1)).inv a1
    have d2 := ((hasDerivAt_id z).add_const ((n:ℝ) + 1)).inv a2
    convert d1.add d2 using 1
    · ext w; simp [one_div]
    · simp
  have hT := hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioo isPreconnected_Ioo hg
    (fun n z hz => term_bound hb hz.1 hz.2 n) (y₀ := y) ⟨h0, hyb⟩
    (by
      have := real_cot_series h0 h1
      by_contra hc
      rw [tsum_eq_zero_of_not_summable hc] at this
      exact absurd this (by
        intro _; exact hc (by
          -- summability of the cot terms
          have := summable_cotTerm (x := (y:ℂ)) (by
            rintro ⟨n, hn⟩
            have : (n : ℝ) = y := by exact_mod_cast hn
            have a' : 0 < n := by exact_mod_cast (this ▸ h0)
            have b' : n < 1 := by exact_mod_cast (this ▸ h1)
            omega)
          have hre := (Complex.reCLM.summable this)
          refine hre.congr fun n => ?_
          simp only [cotTerm, Complex.reCLM_apply]
          rw [show (y:ℂ) - (n + 1) = ((y - (n+1) : ℝ) : ℂ) by push_cast; ring,
            show (y:ℂ) + (n + 1) = ((y + (n+1) : ℝ) : ℂ) by push_cast; ring]
          rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_div,
            ← Complex.ofReal_add, Complex.ofReal_re])))
    ⟨h0, hyb⟩
  have hR := (hasDerivAt_inv h0.ne').add hT
  have hL := hasDerivAt_pi_cot (y := y) (by
    apply (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne')
  have hev : (fun z => π * Real.cot (π * z)) =ᶠ[𝓝 y]
      fun z => z⁻¹ + ∑' n : ℕ, (1 / (z - (n + 1)) + 1 / (z + (n + 1))) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with z hz
    rw [real_cot_series hz.1 hz.2, one_div]
  have := hL.unique (hR.congr_of_eventuallyEq hev)
  have hs : Summable fun n : ℕ => -1 / (y - (n + 1)) ^ 2 + -1 / (y + (n + 1)) ^ 2 :=
    hsum.of_norm_bounded (fun n => term_bound hb h0 hyb n)
  convert hs.hasSum using 1
  rw [this]; simp

/-- Step 1 in the form used for periodization: for `0 < x < π`,
`∑_{k ≥ 0} (1/(x + kπ)² + 1/(x - (k+1)π)²) = 1 / sin² x`. -/
theorem hasSum_inv_sin_sq {x : ℝ} (h0 : 0 < x) (h1 : x < π) :
    HasSum (fun k : ℕ => 1 / (x + k * π) ^ 2 + 1 / (x - (k + 1) * π) ^ 2)
      (1 / Real.sin x ^ 2) := by
  have hpi := Real.pi_pos
  have hy0 : 0 < x / π := by positivity
  have hy1 : x / π < 1 := (div_lt_one hpi).mpr h1
  have H := (inv_sin_sq_series hy0 hy1).mul_left (-1 / π ^ 2)
  have ex : π * (x / π) = x := by field_simp
  rw [ex] at H
  have hne : ∀ n : ℕ, x - (n + 1) * π ≠ 0 := by
    intro n h; have := n.cast_nonneg (α := ℝ); nlinarith
  have hne' : ∀ n : ℕ, x + (n + 1) * π ≠ 0 := by
    intro n h; have := n.cast_nonneg (α := ℝ); nlinarith
  have H2 : HasSum (fun n : ℕ => 1 / (x - (n + 1) * π) ^ 2 + 1 / (x + (n + 1) * π) ^ 2)
      (1 / Real.sin x ^ 2 - 1 / x ^ 2) := by
    convert H using 1
    · ext n
      have a := hne n; have b := hne' n
      have a' : x / π - (n + 1) ≠ 0 := by
        intro h; apply a; field_simp at h; linarith
      have b' : x / π + (n + 1) ≠ 0 := by
        intro h; apply b; field_simp at h; linarith
      field_simp
      ring
    · have := Real.sin_pos_of_pos_of_lt_pi h0 h1
      field_simp
      ring
  have sa : Summable fun n : ℕ => 1 / (x - (n + 1) * π) ^ 2 :=
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => le_add_of_nonneg_right (by positivity)) H2.summable
  have sc : Summable fun n : ℕ => 1 / (x + (n + 1) * π) ^ 2 :=
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => le_add_of_nonneg_left (by positivity)) H2.summable
  have hc : HasSum (fun k : ℕ => 1 / (x + k * π) ^ 2) (1 / x ^ 2 + ∑' n : ℕ, 1 / (x + (n + 1) * π) ^ 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one] using sc.hasSum
  have hsplit := sa.hasSum.add sc.hasSum
  have e := H2.unique hsplit
  convert hc.add sa.hasSum using 1
  linarith

end FangHuang.SG.Int
