module

public import Chord.ChordCurveStrictDifferential

@[expose] public section

/-! The integral of τ times the chord weight is a difference of
two weights of consecutive dimensions with the same denominator. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

theorem curveTau_mul_curveWeight_eq_difference {d : ℕ} (hd : 0 < d)
    (m δ s : ℝ) {V : ℝ} (hV : 0 < V) :
    curveTau d m V s*curveWeight d m δ V s =
      (d : ℝ)/V*(curveWeight d m δ V s-
        curveWeight (d+1) m δ (V*((d+1 : ℕ) : ℝ)/(d : ℝ)) s) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd₁ : (0 : ℝ) < (d+1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hV' : V*((d+1 : ℕ) : ℝ)/(d : ℝ)/((d+1 : ℕ) : ℝ) = V/(d : ℝ) := by
    field_simp [hd'.ne', hd₁.ne']
  have hDen : curveDenominator (d+1) m (V*((d+1 : ℕ) : ℝ)/(d : ℝ)) s =
      curveDenominator d m V s := by
    unfold curveDenominator
    rw [hV']
  let N := curveDenominator d m V s
  have hN : 0 < N := curveDenominator_pos d m s hV.le
  unfold curveTau curveWeight
  rw [hDen]
  change g m s/N*(Real.exp ((1-m-δ)*s)/N^(d+1)) =
    (d : ℝ)/V*(Real.exp ((1-m-δ)*s)/N^(d+1)-Real.exp ((1-m-δ)*s)/N^(d+2))
  rw [show N^(d+2)=N^(d+1)*N by exact pow_succ _ _]
  field_simp [hN.ne',pow_ne_zero _ hN.ne',hV.ne']
  unfold N curveDenominator
  field_simp [hd'.ne']
  ring

theorem integral_tau_mul_curveWeight_eq_difference {d : ℕ} (hd : 0 < d)
    (p : CurveParameters) (hp : p ∈ curveParameterDomain d) {σ : ℝ} (hσ : |σ| = 1)
    (h₀ : IntegrableOn (fun a => curveWeight d p.1 p.2.1 p.2.2 (σ*a)) (Ioi 0))
    (h₁ : IntegrableOn (fun a => curveWeight (d+1) p.1 p.2.1
      (p.2.2*((d+1 : ℕ) : ℝ)/(d : ℝ)) (σ*a)) (Ioi 0)) :
    (∫ a in Ioi 0, curveTau d p.1 p.2.2 (σ*a)*curveWeight d p.1 p.2.1 p.2.2 (σ*a)) =
      (d : ℝ)/p.2.2*(curveHalfIntegral d σ p-
        curveHalfIntegral (d+1) σ (p.1,p.2.1,p.2.2*((d+1 : ℕ) : ℝ)/(d : ℝ))) := by
  simp_rw [curveTau_mul_curveWeight_eq_difference hd p.1 p.2.1 _ hp.2.2]
  unfold curveHalfIntegral
  rw [integral_const_mul,integral_sub h₀ h₁]

end Chord.AnalyticKernel
