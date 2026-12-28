module

public import Mathlib.MeasureTheory.Integral.Prod
public import Joined.WindowMerge.ContinuousCutoffIBP

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WindowMerge

noncomputable section

/-- Layer cake at a random start, followed by Fubini on the common
clipped relative-time interval. -/
theorem random_split_cutoff_fubini {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Ω → ℝ) (b u : ℝ) (hbu : b ≤ u)
    (φ φ' : ℝ → ℝ) (hd : ∀ z, HasDerivAt φ (φ' z) z)
    (hY : ∀ x, Y x ∈ Icc b u)
    (hi : ∀ x, IntervalIntegrable (fun t => φ' (X x+t)) volume b u)
    (hb : Integrable (fun x => φ (X x+b)) μ)
    (hI : Integrable (fun q : Ω × ℝ => if q.2 ≤ Y q.1 then φ' (X q.1+q.2) else 0)
      (μ.prod (volume.restrict (Ioc b u)))) :
    (∫ x, φ (X x+Y x) ∂μ) =
      (∫ x, φ (X x+b) ∂μ)+(∫ t in b..u, ∫ x, if t ≤ Y x then φ' (X x+t) else 0 ∂μ) := by
  let K (x : Ω) (t : ℝ) := if t ≤ Y x then φ' (X x+t) else 0
  have hLayer (x : Ω) : φ (X x+Y x) = φ (X x+b)+∫ t in b..u, K x t :=
    clipped_cutoff_primitive (fun t => φ (X x+t)) (fun t => φ' (X x+t)) b (Y x) u
      (hY x).1 (hY x).2
      (fun z => (hd (X x+z)).comp z ((hasDerivAt_id z).const_add (X x)) |>.congr_deriv (by simp))
      (hi x)
  have hKw : Integrable (fun x => ∫ t in b..u, K x t) μ := by
    simp_rw [intervalIntegral.integral_of_le hbu]
    exact hI.integral_prod_left
  simp_rw [hLayer]
  rw [integral_add hb hKw]
  simp_rw [intervalIntegral.integral_of_le hbu]
  rw [integral_integral_swap hI]

/-- After integrating the two random-cutoff identities, a bound on
their difference in each relative-time slice gives the integrated
split identity with the specified covariance and jump contributions. -/
theorem random_split_integrated_difference {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Y Z : Ω → ℝ) (b u : ℝ) (hbu : b ≤ u)
    (φ φ' : ℝ → ℝ) (hd : ∀ z, HasDerivAt φ (φ' z) z)
    (hY : ∀ x, Y x ∈ Icc b u) (hZ : ∀ x, Z x ∈ Icc b u)
    (hi : ∀ x, IntervalIntegrable (fun t => φ' (X x+t)) volume b u)
    (hb : Integrable (fun x => φ (X x+b)) μ)
    (hIY : Integrable (fun q : Ω × ℝ => if q.2 ≤ Y q.1 then φ' (X q.1+q.2) else 0)
      (μ.prod (volume.restrict (Ioc b u))))
    (hIZ : Integrable (fun q : Ω × ℝ => if q.2 ≤ Z q.1 then φ' (X q.1+q.2) else 0)
      (μ.prod (volume.restrict (Ioc b u))))
    (Q D R : ℝ → ℝ) (hQ : IntervalIntegrable Q volume b u)
    (hD : IntervalIntegrable D volume b u) (hR : IntervalIntegrable R volume b u)
    (hSlice : ∀ᵐ t ∂volume.restrict (Ioc b u),
      (∫ x, if t ≤ Y x then φ' (X x+t) else 0 ∂μ) -
        (∫ x, if t ≤ Z x then φ' (X x+t) else 0 ∂μ) = Q t+D t+R t) :
    (∫ x, φ (X x+Y x) ∂μ) - (∫ x, φ (X x+Z x) ∂μ) =
      (∫ t in b..u, Q t)+(∫ t in b..u, D t)+(∫ t in b..u, R t) := by
  rw [random_split_cutoff_fubini μ X Y b u hbu φ φ' hd hY hi hb hIY,
    random_split_cutoff_fubini μ X Z b u hbu φ φ' hd hZ hi hb hIZ]
  have hYt : IntervalIntegrable (fun t => ∫ x, if t ≤ Y x then φ' (X x+t) else 0 ∂μ) volume b u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hbu).2 hIY.integral_prod_right
  have hZt : IntervalIntegrable (fun t => ∫ x, if t ≤ Z x then φ' (X x+t) else 0 ∂μ) volume b u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hbu).2 hIZ.integral_prod_right
  rw [add_sub_add_left_eq_sub,← intervalIntegral.integral_sub hYt hZt,
    ← intervalIntegral.integral_add hQ hD,← intervalIntegral.integral_add (hQ.add hD) hR]
  simp_rw [intervalIntegral.integral_of_le hbu]
  exact integral_congr_ae hSlice

end
end WindowMerge
