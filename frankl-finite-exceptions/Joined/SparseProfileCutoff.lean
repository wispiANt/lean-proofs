module

public import Joined.SparseCoreMass
public import Joined.SparseCoreProbability
public import Joined.SparseLatticeIndex
public import Joined.SparseNormalizedProfile

@[expose] public section

/-! The cutoffs for normalizing the central hypergeometric profile. -/

open Finset

noncomputable section

namespace Diffuse

theorem sparse_cutoff_geometry {l s h : ℕ}
    (hh : 20 ≤ h) (hhl : 2*h ≤ l) (hs : l ≤ 3*s) (hsl : 2*s ≤ l) :
    let μ := (h : ℝ)*s/l
    let σ := Real.sqrt (splitMatchedVariance l s h)
    let u := Real.sqrt (h : ℝ)
    h/3 ≤ μ ∧ μ ≤ h/2 ∧ 1 ≤ σ ∧ u/5 ≤ σ ∧ σ ≤ u := by
  intro μ σ u
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hs' : (l : ℝ) ≤ 3*s := by exact_mod_cast hs
  have hsl' : (2 : ℝ)*s ≤ l := by exact_mod_cast hsl
  have hh' : (2 : ℝ)*h ≤ l := by exact_mod_cast hhl
  have hv := split_matched_variance_bounds (l : ℝ) s h hl (by positivity) (by linarith)
    (by linarith) (by linarith)
  have hh₀ : (20 : ℝ) ≤ h := by exact_mod_cast hh
  have hu : 0 ≤ u := by positivity
  have hu₂ : u^2 = h := Real.sq_sqrt (by positivity)
  refine ⟨(le_div_iff₀ hl).mpr ?_, (div_le_iff₀ hl).mpr ?_, ?_, ?_, Real.sqrt_le_sqrt hv.2⟩
  · nlinarith [mul_le_mul_of_nonneg_left hs' (show (0 : ℝ) ≤ h by positivity)]
  · nlinarith [mul_le_mul_of_nonneg_left hsl' (show (0 : ℝ) ≤ h by positivity)]
  · apply Real.le_sqrt_of_sq_le
    linarith [hv.1]
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow,hu₂]
    linarith [hv.1, Nat.cast_nonneg (α := ℝ) h]

/-- The cubic profile also lies under a quadratic envelope in a fixed
relative neighbourhood of the count mean. -/
theorem split_profile_cutoff {l s h k₀ k : ℕ}
    (hh : 20 ≤ h) (hhl : 2*h ≤ l) (hs : l ≤ 3*s) (hsl : 2*s ≤ l)
    (h₀ : |(k₀ : ℝ)-(h : ℝ)*s/l| ≤ 1)
    (hk : |(k : ℝ)-(h : ℝ)*s/l| < h/1000000) :
    let η := ((k : ℝ)-(h : ℝ)*s/l)/Real.sqrt (splitMatchedVariance l s h)
    let ε := 4000/Real.sqrt (h : ℝ)
    ∃ E : ℝ, |E| ≤ ε*(1+|η|^3) ∧ |E| ≤ ε + η^2/8 ∧
      splitAtom l s h k = splitAtom l s h k₀ * Real.exp (-(η^2/2)+E) := by
  intro η ε
  let σ := Real.sqrt (splitMatchedVariance l s h)
  let u := Real.sqrt (h : ℝ)
  have hu : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < h by omega))
  have hu₂ : u^2 = h := Real.sq_sqrt (by positivity)
  obtain ⟨_,_,hσ₁,hσ₀,_⟩ := sparse_cutoff_geometry hh hhl hs hsl
  obtain ⟨E,hE,hq⟩ := split_atom_normalized_profile (by omega) hhl hs hsl h₀
    (show |(k : ℝ)-(h : ℝ)*s/l| ≤ h/12 from by linarith [Nat.cast_nonneg (α := ℝ) h])
  change |E| ≤ 4000*(1+|η|^3)/u at hE
  have hη : |η| ≤ u/200000 := by
    have hσ : 0 < σ := by linarith
    dsimp [η]
    rw [abs_div, abs_of_pos hσ]
    apply (div_le_iff₀ hσ).mpr
    nlinarith [mul_le_mul_of_nonneg_left hσ₀ (show 0 ≤ u/200000 by positivity)]
  have he : |E| ≤ ε*(1+|η|^3) := by
    dsimp [ε]
    convert hE using 1
    ring
  have heη : ε*|η| ≤ 1/8 := by
    have h := mul_le_mul_of_nonneg_left hη (show 0 ≤ ε by positivity)
    have heq : ε*(u/200000) = 1/50 := by
      change (4000/u)*(u/200000) = (1:ℝ)/50
      field_simp [hu.ne']
      norm_num
    rw [heq] at h
    exact h.trans (by norm_num)
  refine ⟨E,he,he.trans ?_,hq⟩
  nlinarith [mul_le_mul_of_nonneg_right heη (sq_nonneg |η|), sq_abs η]

end Diffuse
