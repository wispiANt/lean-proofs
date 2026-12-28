module

public import Chord.ChordCurveIntegralDifferential
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Strict differentiation of the residual on its open range of
finite and positive half-integrals. -/

open Filter Set MeasureTheory
open scoped Topology

namespace Chord.AnalyticKernel

def curveParameterDomain (d : ℕ) : Set CurveParameters :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.1 ∈ curveDeficitInterval d p.1 ∧ 0 < p.2.2}

theorem isOpen_curveParameterDomain (d : ℕ) : IsOpen (curveParameterDomain d) := by
  have hμ : IsOpen {p : CurveParameters | p.1 ∈ Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage continuous_fst
  have hD₀ : IsOpen {p : CurveParameters | -(d : ℝ)*(1-p.1) < p.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hD₁ : IsOpen {p : CurveParameters | p.2.1 < 1+(d : ℝ)*p.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hV : IsOpen {p : CurveParameters | 0 < p.2.2} :=
    isOpen_lt continuous_const (by fun_prop)
  exact hμ.inter ((hD₀.inter hD₁).inter hV)

theorem halfIntegral_differential_on_domain {d : ℕ} (hd : 0 < d) (p : CurveParameters)
    (hp : p ∈ curveParameterDomain d) {σ : ℝ} (hσ : |σ| = 1) :
    HasFDerivAt (curveHalfIntegral d σ) (halfIntegralDifferential d σ p) p ∧
      ContinuousAt (halfIntegralDifferential d σ) p := by
  rcases hp with ⟨hm,hδ,hV⟩
  let θ := min (p.2.1+(d : ℝ)*(1-p.1)) (1+(d : ℝ)*p.1-p.2.1)/3
  have hpos : 0 < p.2.1+(d : ℝ)*(1-p.1) := by linarith only [hδ.1]
  have hneg : 0 < 1+(d : ℝ)*p.1-p.2.1 := sub_pos.mpr hδ.2
  have hθ : 0 < θ := div_pos (lt_min hpos hneg) (by norm_num)
  have hv : 0 < p.2.2/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  apply halfIntegral_differential_and_continuity hd p hσ hV hθ
  have hs := abs_eq_abs.mp (show |σ| = |(1 : ℝ)| by simpa only [abs_one] using hσ)
  rcases hs with rfl | rfl
  · simp only [one_mul]
    apply integrableOn_curveWeight_pos_exponential_moment hm.2 hv
    have he := min_le_left (p.2.1+(d : ℝ)*(1-p.1)) (1+(d : ℝ)*p.1-p.2.1)
    dsimp [θ]
    linarith only [hpos,he]
  · simp only [neg_one_mul]
    apply integrableOn_curveWeight_neg_exponential_moment hm.1 hv
    have he := min_le_right (p.2.1+(d : ℝ)*(1-p.1)) (1+(d : ℝ)*p.1-p.2.1)
    dsimp [θ]
    linarith only [hneg,he]

theorem hasStrictFDerivAt_halfIntegral {d : ℕ} (hd : 0 < d) (p : CurveParameters)
    (hp : p ∈ curveParameterDomain d) {σ : ℝ} (hσ : |σ| = 1) :
    HasStrictFDerivAt (curveHalfIntegral d σ) (halfIntegralDifferential d σ p) p := by
  apply hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
  · filter_upwards [(isOpen_curveParameterDomain d).mem_nhds hp] with q hq
    exact (halfIntegral_differential_on_domain hd q hq hσ).1
  · exact (halfIntegral_differential_on_domain hd p hp hσ).2

end Chord.AnalyticKernel
