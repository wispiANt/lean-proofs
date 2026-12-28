module

public import Joined.SparseProfile

@[expose] public section

/-! Uniform standardized cubic error of the sparse split profile. -/

namespace Diffuse

private theorem central_split_atom_pos {l s h k : ℕ}
    (hh : 12 ≤ h) (hhl : 2 * h ≤ l) (hs : l ≤ 3 * s) (hsl : 2 * s ≤ l)
    (hk : |(k : ℝ) - (h : ℝ) * s / l| ≤ h / 12) :
    0 < splitAtom l s h k := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hsl' : (2 : ℝ) * s ≤ l := by exact_mod_cast hsl
  have hmean : (h : ℝ) * s / l ≤ h / 2 := by
    apply (div_le_iff₀ hl).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsl' (show (0 : ℝ) ≤ h by positivity)]
  have hkh : k ≤ h := by
    exact_mod_cast (show (k : ℝ) ≤ h by linarith [(abs_le.mp hk).2, Nat.cast_nonneg (α := ℝ) h])
  have hks : k ≤ s := by
    have hs' : (l : ℝ) ≤ 3 * s := by exact_mod_cast hs
    have hh' : (2 : ℝ) * h ≤ l := by exact_mod_cast hhl
    exact_mod_cast (show (k : ℝ) ≤ s by linarith [(abs_le.mp hk).2, Nat.cast_nonneg (α := ℝ) h])
  rw [splitAtom, ite_eq_left hkh]
  exact div_pos (mul_pos (by exact_mod_cast Nat.choose_pos hks)
    (by exact_mod_cast Nat.choose_pos (show h - k ≤ l - s by omega)))
    (by exact_mod_cast Nat.choose_pos (show h ≤ l by omega))

private theorem cubic_profile_constant (u : ℝ) (hu : 0 ≤ u) :
    (2 + u) * (138 + 128 * (1 + u)^2) + 10 ≤ 4000 * (1 + u^3) := by
  have hu₃ : 0 ≤ u ^ 3 := pow_nonneg hu _
  rcases le_total u 1 with h | h
  · have h₂ : u ^ 2 ≤ 1 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr h)]
    nlinarith
  · have h₂ : u ^ 2 ≤ u ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg u)]
    have h₁ : u ≤ u ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right h hu]
    nlinarith

/-- In standard deviation units, the central hypergeometric atom is the
reference atom times a Gaussian profile with uniform cubic error. -/
theorem split_atom_normalized_profile {l s h k₀ k : ℕ}
    (hh : 12 ≤ h) (hhl : 2 * h ≤ l) (hs : l ≤ 3 * s) (hsl : 2 * s ≤ l)
    (h₀ : |(k₀ : ℝ) - (h : ℝ) * s / l| ≤ 1)
    (hk : |(k : ℝ) - (h : ℝ) * s / l| ≤ h / 12) :
    let μ := (h : ℝ) * s / l
    let v := splitMatchedVariance l s h
    let η := ((k : ℝ) - μ) / Real.sqrt v
    ∃ E : ℝ, |E| ≤ 4000 * (1 + |η| ^ 3) / Real.sqrt h ∧
      splitAtom l s h k = splitAtom l s h k₀ * Real.exp (-(η ^ 2 / 2) + E) := by
  intro μ v η
  let t := Real.sqrt (h : ℝ)
  let u := |η|
  let R := max 1 |(k : ℝ) - μ|
  have hh' : (12 : ℝ) ≤ h := by exact_mod_cast hh
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hvar := split_matched_variance_bounds (l : ℝ) s h hl (by positivity)
    (by have hh₂ : (2 : ℝ) * h ≤ l := by exact_mod_cast hhl
        linarith)
    (by have hs₃ : (l : ℝ) ≤ 3 * s := by exact_mod_cast hs
        linarith)
    (by have hs₂ : (2 : ℝ) * s ≤ l := by exact_mod_cast hsl
        linarith)
  have hv : 0 < v := by dsimp [v]; linarith [hvar.1]
  have ht₁ : 1 ≤ t := Real.le_sqrt_of_sq_le (by nlinarith)
  have ht : 0 < t := by linarith
  have ht₂ : t ^ 2 = h := Real.sq_sqrt (by positivity)
  have hv' : Real.sqrt v ≤ t := Real.sqrt_le_sqrt hvar.2
  have hη : |(k : ℝ) - μ| = Real.sqrt v * u := by
    dsimp [u, η]
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    field_simp [(Real.sqrt_pos.mpr hv).ne']
  have hη₂ : η ^ 2 = ((k : ℝ) - μ)^2 / v := by
    dsimp [η]
    rw [div_pow, Real.sq_sqrt hv.le]
  have hu : 0 ≤ u := abs_nonneg _
  have hR : R ≤ t * (1 + u) := by
    apply max_le
    · nlinarith [mul_nonneg ht.le hu]
    · rw [hη, mul_add, mul_one]
      linarith [mul_le_mul_of_nonneg_right hv' hu]
  have hR' : R + 1 ≤ t * (2 + u) := by
    linarith [show t * (2 + u) = t * (1 + u) + t by ring]
  have hR₀ : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hinv : 1 / (2 * v) ≤ 10 / (h : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    linarith [hvar.1]
  have hR₂ : R^2 / (h : ℝ)^2 ≤ (1 + u)^2 / h := by
    calc
      _ ≤ (t * (1 + u))^2 / (h : ℝ)^2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hR₀ hR 2) (sq_nonneg _)
      _ = _ := by rw [mul_pow,ht₂]; field_simp
  have hprofile := split_atom_matched_profile hh hhl hs hsl h₀ hk
  dsimp only at hprofile
  change |Real.log (splitAtom l s h k) - Real.log (splitAtom l s h k₀) +
      (((k : ℝ) - μ)^2 - ((k₀ : ℝ) - μ)^2) / (2 * v)| ≤
    (R + 1) * (128 * (1 / (h : ℝ) + R^2 / (h : ℝ)^2) + 1 / (2 * v)) at hprofile
  let E := Real.log (splitAtom l s h k) - Real.log (splitAtom l s h k₀) + η ^ 2 / 2
  have hzero : ((k₀ : ℝ) - μ)^2 / (2 * v) ≤ 10 / (h : ℝ) := by
    refine (div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ 2*v)).trans hinv
    nlinarith [sq_abs ((k₀ : ℝ) - μ), mul_nonneg (sub_nonneg.mpr h₀) (by positivity : 0 ≤ 1 + |(k₀ : ℝ) - μ|)]
  have hE : |E| ≤ (R + 1) * (128 * (1 / (h : ℝ) + R^2 / (h : ℝ)^2) + 1 / (2 * v)) + 10 / (h : ℝ) := by
    unfold E
    rw [hη₂, show ∀ a b c d : ℝ, a + b / c / 2 = (a + (b-d)/(2*c)) + d/(2*c) by
      intro a b c d; ring]
    exact (abs_add_le _ _).trans (add_le_add hprofile
      (by rwa [abs_of_nonneg (by positivity)]))
  refine ⟨E, hE.trans ?_, ?_⟩
  · have hb : (128 * (1 / (h : ℝ) + R^2 / (h : ℝ)^2) + 1 / (2 * v)) ≤
        (138 + 128*(1+u)^2) / h := by
      calc
        _ ≤ 128 * (1 / (h : ℝ) + (1+u)^2 / h) + 10 / (h : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hR₂) (by norm_num)) hinv
        _ = _ := by ring
    have hmain := mul_le_mul hR' hb (by positivity) (by positivity : 0 ≤ t*(2+u))
    have htail : 10 / (h : ℝ) ≤ 10 / t := by
      apply div_le_div_of_nonneg_left (by norm_num) ht
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
    change _ ≤ 4000 * (1 + u^3) / t
    refine (add_le_add hmain htail).trans ?_
    rw [← ht₂]
    have he : t * (2+u) * ((138 + 128 * (1+u)^2) / t ^ 2) =
        ((2+u) * (138 + 128 * (1+u)^2)) / t := by field_simp [ht.ne']
    rw [he, ← add_div]
    exact div_le_div_of_nonneg_right (cubic_profile_constant u hu) ht.le
  · have hp := central_split_atom_pos hh hhl hs hsl hk
    have hp₀ := central_split_atom_pos hh hhl hs hsl (k := k₀) (h₀.trans (by linarith))
    have he : -(η ^ 2 / 2) + E =
        Real.log (splitAtom l s h k) - Real.log (splitAtom l s h k₀) := by dsimp [E]; ring
    rw [he, Real.exp_sub, Real.exp_log hp, Real.exp_log hp₀]
    field_simp

end Diffuse
