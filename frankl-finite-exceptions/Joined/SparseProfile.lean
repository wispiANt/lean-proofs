module

public import Joined.SparseAtoms
public import Joined.SparseLocalShape
public import Joined.SparseVariance

@[expose] public section

/-! Application of the adjacent ratio to the centered hypergeometric profile. -/

open Finset

namespace Diffuse

/-- Comparing a central atom to a reference atom within one lattice unit
of the mean gives the required cubic log-profile error. -/
theorem split_atom_matched_profile {l s h k₀ k : ℕ}
    (hh : 12 ≤ h) (hhl : 2 * h ≤ l) (hs : l ≤ 3 * s) (hsl : 2 * s ≤ l)
    (h₀ : |(k₀ : ℝ) - (h : ℝ) * s / l| ≤ 1)
    (hk : |(k : ℝ) - (h : ℝ) * s / l| ≤ h / 12) :
    let μ := (h : ℝ) * s / l
    let v := splitMatchedVariance l s h
    let R := max 1 |(k : ℝ) - μ|
    |Real.log (splitAtom l s h k) - Real.log (splitAtom l s h k₀) +
      (((k : ℝ) - μ)^2 - ((k₀ : ℝ) - μ)^2) / (2 * v)| ≤
      (R + 1) * (128 * (1 / (h : ℝ) + R^2 / (h : ℝ)^2) + 1 / (2 * v)) := by
  intro μ v R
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
  have hR : R ≤ (h : ℝ) / 12 := max_le (by linarith) hk
  have hbound₀ : |(k₀ : ℝ) - μ| ≤ R := h₀.trans (le_max_left _ _)
  have hbound : |(k : ℝ) - μ| ≤ R := le_max_right _ _
  have hinter (a b : ℕ) (ha : |(a : ℝ) - μ| ≤ R) (hb : |(b : ℝ) - μ| ≤ R)
      (j : ℕ) (hj : j ∈ Ico a b) : |(j : ℝ) - μ| ≤ R := by
    obtain ⟨haj, hjb⟩ := mem_Ico.mp hj
    have haj' : (a : ℝ) ≤ j := by exact_mod_cast haj
    have hjb' : (j : ℝ) ≤ b := by exact_mod_cast hjb.le
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp hb).2]⟩
  have hscaled (a b : ℕ) (hab : a ≤ b) (ha : |(a : ℝ) - μ| ≤ R) (hb : |(b : ℝ) - μ| ≤ R)
      (hd : ((b - a : ℕ) : ℝ) ≤ R + 1) :
      |Real.log (splitAtom l s h b) - Real.log (splitAtom l s h a) +
        (((b : ℝ) - μ)^2 - ((a : ℝ) - μ)^2) / (2 * v)| ≤
        (R + 1) * (128 * (1 / (h : ℝ) + R^2 / (h : ℝ)^2) + 1 / (2 * v)) := by
    refine (split_local_shape_between (splitAtom l s h) a b hab μ h v R 128 hv (by norm_num)
      (hinter a b ha hb) (fun j hj => split_atom_log_ratio_error hh hhl hs hsl
        ((hinter a b ha hb j hj).trans hR))).trans ?_
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  rcases le_total k₀ k with h | h
  · apply hscaled k₀ k h hbound₀ hbound
    rw [Nat.cast_sub h]
    linarith [(abs_le.mp h₀).1, (abs_le.mp hbound).2]
  · have hp := hscaled k k₀ h hbound hbound₀ (by
      rw [Nat.cast_sub h]
      linarith [(abs_le.mp h₀).2, (abs_le.mp hbound).1])
    rw [← abs_neg]
    convert hp using 2
    ring

end Diffuse
