module

public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Chord

theorem chord_initial_product_bound {u c : ℝ}
    (h : (5/3 ≤ u ∧ 1 ≤ c) ∨ (2 ≤ u ∧ 91/100 ≤ c)) :
    (5/8 : ℝ)*(u+c) ≤ u*c := by
  rcases h with ⟨hu,hc⟩ | ⟨hu,hc⟩
  · have hprod := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hc)
    nlinarith only [hu,hc,hprod]
  · have hprod := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hc)
    nlinarith only [hu,hc,hprod]

theorem chord_initial_variance_margin {u c δ f h μ : ℝ}
    (hu : 0 < u) (hc : 0 < c) (hδ : 1+δ ≤ u)
    (hf : f ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (hh' : h ≤ 1/7)
    (hμ : μ = (u+f*c)*h) (hμ₁ : μ ≤ 1) (hlarge : 2*μ < f*(1+h))
    (hgeom : (5/8 : ℝ)*(u+c) ≤ u*c) :
    (1+δ)*(1-μ)+(109/100)*μ^2 ≤ u*(1-u*h) := by
  have hμ₀ : 0 < μ := hμ ▸ mul_pos (add_pos_of_pos_of_nonneg hu (mul_nonneg hf.1 hc.le)) hh
  have hx : μ ≤ (u+c)*h := by
    rw [hμ]
    exact mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_of_le_one_left hc.le hf.2) _) hh.le
  have hbase : (5/8 : ℝ)*μ ≤ u*c*h :=
    (mul_le_mul_of_nonneg_left hx (by norm_num)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hgeom hh.le)
  have hfirst := mul_le_mul_of_nonneg_left hbase hf.1
  have hlarge' := mul_lt_mul_of_pos_left hlarge hμ₀
  have hScale : f*μ*(1+h) ≤ f*μ*(8/7) :=
    mul_le_mul_of_nonneg_left (by linarith only [hh']) (mul_nonneg hf.1 hμ₀.le)
  have hvar : (109/100 : ℝ)*μ^2 ≤ u*f*c*h := by
    nlinarith only [hfirst,hlarge',hScale,sq_nonneg μ]
  have h₁ := mul_le_mul_of_nonneg_right hδ (sub_nonneg.mpr hμ₁)
  calc
    _ ≤ u*(1-μ)+u*f*c*h := add_le_add h₁ hvar
    _ = _ := by
      rw [hμ]
      ring

end Chord
