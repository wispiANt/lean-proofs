module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

def finiteTiltMGF {Ω : Type*} [Fintype Ω] (w V : Ω → ℝ) (θ : ℝ) : ℝ :=
  ∑ x, w x*Real.exp (θ*V x)

private theorem finite_tilt_mgf_pos {Ω : Type*} [Fintype Ω] (w V : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hW : ∑ x, w x = 1) (θ : ℝ) :
    0 < finiteTiltMGF w V θ := by
  have hx : ∃ x, 0 < w x := by
    by_contra! h
    have hz (x) : w x = 0 := le_antisymm (h x) (hw x)
    simp only [hz,Finset.sum_const_zero,zero_ne_one] at hW
  obtain ⟨x,hx⟩ := hx
  exact (mul_pos hx (Real.exp_pos _)).trans_le
    (Finset.single_le_sum (fun y _ => mul_nonneg (hw y) (Real.exp_nonneg _)) (Finset.mem_univ x))

/-- Differentiation of the finite log moment-generating function
gives the mean under the exponential tilt. -/
theorem finite_tilt_log_deriv {Ω : Type*} [Fintype Ω] (w V : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hW : ∑ x, w x = 1) (θ : ℝ) :
    HasDerivAt (fun t => Real.log (finiteTiltMGF w V t))
      ((∑ x, w x*Real.exp (θ*V x)*V x)/finiteTiltMGF w V θ) θ := by
  have hd (x : Ω) : HasDerivAt (fun t => w x*Real.exp (t*V x))
      (w x*Real.exp (θ*V x)*V x) θ := by
    have hd := (((hasDerivAt_id θ).mul_const (V x)).exp.const_mul (w x))
    simpa only [id_eq,one_mul,mul_assoc] using hd
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => hd x)
  exact hs.log (finite_tilt_mgf_pos w V hw hW θ).ne'

/-- For a finite law, a uniform error bound on the tilted mean over
the entire parameter interval bounds the quadratic log-normalizer
error by that derivative bound times the length of the interval. -/
theorem finite_tilt_log_quadratic {Ω : Type*} [Fintype Ω] (w V : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hW : ∑ x, w x = 1) (σ θ E : ℝ)
    (hE : ∀ t ∈ Set.uIcc 0 θ,
      |(∑ x, w x*Real.exp (t*V x)*V x)/finiteTiltMGF w V t-σ*t| ≤ E) :
    |Real.log (finiteTiltMGF w V θ)-σ*θ^2/2| ≤ E*|θ| := by
  let f (t : ℝ) := Real.log (finiteTiltMGF w V t)-σ*t^2/2
  have hd (t : ℝ) : HasDerivAt f
      ((∑ x, w x*Real.exp (t*V x)*V x)/finiteTiltMGF w V t-σ*t) t := by
    have hp := ((hasDerivAt_pow 2 t).const_mul σ).div_const 2
    convert (finite_tilt_log_deriv w V hw hW t).sub hp using 1 <;> simp <;> ring
  have hz : f 0 = 0 := by simp [f,finiteTiltMGF,hW]
  have H : Convex ℝ (Set.uIcc 0 θ) := by rw [Set.uIcc]; exact convex_Icc _ _
  have h := H.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => by simpa [Real.norm_eq_abs] using hE t ht)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [hz,f,Real.norm_eq_abs] using h

end
end WindowMerge
