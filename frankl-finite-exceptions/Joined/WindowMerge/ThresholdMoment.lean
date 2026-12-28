module

public import Joined.WindowMerge.CompactError
public import Joined.WindowMerge.ProbabilityMesh

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace WindowMerge

theorem threshold_mean_obstruction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hi : Integrable X μ)
    (hj : Integrable (fun x => (max (X x) 0)^2) μ) (d R : ℝ) (hd : 0 < d) (hr : 0 < R) :
    (∫ x, X x ∂μ)+d ≤ (∫ x, (max (X x) 0)^2 ∂μ)/R+
      (R+d)*μ.real {x | -d < X x} := by
  let E := {x | -d < X x}
  let S := toMeasurable μ E
  let I := S.indicator (1 : Ω → ℝ)
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have hI : Integrable I μ := (integrable_const (1:ℝ)).indicator hs
  have he (x) : X x+d ≤ (max (X x) 0)^2/R+(R+d)*I x := by
    by_cases hx : x ∈ S
    · simp only [I,indicator_of_mem hx,Pi.one_apply,mul_one]
      have h : X x-R ≤ (max (X x) 0)^2/R := by
        rw [le_div_iff₀ hr]
        nlinarith [mul_le_mul_of_nonneg_right (le_max_left (X x) 0) hr.le,
          sq_nonneg (max (X x) 0-R)]
      linarith
    have hn : X x ≤ -d := le_of_not_gt (fun h => hx (subset_toMeasurable μ E h))
    simp only [I,indicator_of_notMem hx,mul_zero,add_zero]
    exact (show X x+d ≤ 0 by linarith).trans (by positivity)
  have h := integral_mono (hi.add (integrable_const d)) ((hj.div_const R).add (hI.const_mul (R+d))) he
  simp only [Pi.add_apply,integral_add hi (integrable_const d),
    integral_add (hj.div_const R) (hI.const_mul (R+d)),integral_const,probReal_univ,one_smul,
    integral_div,integral_const_mul,I,integral_indicator_one hs] at h
  simpa only [S,E,measureReal_def,measure_toMeasurable] using h
end WindowMerge
