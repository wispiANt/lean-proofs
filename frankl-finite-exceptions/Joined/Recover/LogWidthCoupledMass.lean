module

public import Joined.Recover.BridgeBlockBracket
public import Joined.Recover.GaussianTailWidth

@[expose] public section

open Diffuse MeasureTheory ProbabilityTheory
open scoped symmDiff

namespace Window.Recover

theorem unit_bridge_score_gaussian {n : ℕ} (u : Vec n) (hu : ‖u‖ = 1) :
    MeasurePreserving (inner ℝ u) (stdGaussian (Vec n)) (gaussianReal 0 1) := by
  let L : StrongDual ℝ (Vec n) := innerSL ℝ u
  refine ⟨L.continuous.measurable,?_⟩
  change Measure.map L (stdGaussian (Vec n)) = _
  rw [IsGaussian.map_eq_gaussianReal,variance_dual_stdGaussian,
    integral_strongDual_stdGaussian,innerSL_apply_norm,hu]
  simp

theorem bridge_coupled_halfspace_mass {a : Parameters} (μ : Measure (Row a.n × Vec a.n))
    (hMap : μ.map Prod.snd = stdGaussian (Vec a.n)) (u : Vec a.n) (hu : ‖u‖ = 1) (z : ℝ) :
    μ.real {x | inner ℝ u x.2 ≤ z} = HalfBound.Phi z := by
  have hu' := unit_bridge_score_gaussian u hu
  have hMap' : μ.map (fun x => inner ℝ u x.2) = gaussianReal 0 1 := by
    rw [show (fun x : Row a.n × Vec a.n => inner ℝ u x.2) = (inner ℝ u) ∘ Prod.snd from rfl,
      ← Measure.map_map hu'.measurable measurable_snd,hMap,hu'.map_eq]
  unfold HalfBound.Phi Measure.real
  rw [← hMap']
  apply congrArg ENNReal.toReal
  exact (Measure.map_apply (f := fun x : Row a.n × Vec a.n => inner ℝ u x.2)
    (hu'.measurable.comp measurable_snd) measurableSet_Iic).symm

/-- A coupling bracket at the central cut controls its benchmark block by the
same one-dimensional Gaussian threshold as the enlarged carrier. -/
theorem bridge_coupled_block_mass {a : Parameters} (K : ℕ) {σ : ℝ}
    (hσ : 0 < σ) (hm : 0 < width a K) (hmn : width a K < a.n)
    (error : ℕ → ℝ) (μ : Measure (Row a.n × Vec a.n)) [IsProbabilityMeasure μ]
    (hSlice : μ.real {x | x.1 ∉ Window.slice a.n a.d} = 0)
    (hMap : μ.map Prod.snd = stdGaussian (Vec a.n)) {Z h e : ℝ}
    (hZ : 0 ≤ Z) (hh : 0 ≤ h) (hhZ : Z*h ≤ 1)
    (hE : μ.real (bridgeBad a σ error) ≤ e)
    (hCenter :
      let den := σ*‖prefixVec a.n (width a K)‖
      |((K : ℝ)-a.p*width a K)/den+Z| + error (width a K)/den ≤ h) :
    μ.real ({x | inner ℝ (unitPrefix a.n (width a K)) x.2 ≤ -Z} ∆
      (Prod.fst ⁻¹' (block a K : Set (Row a.n)))) ≤
        e+2*Real.exp 3*h*(1+Z)*HalfBound.Phi (-Z) := by
  let m := width a K
  let u := unitPrefix a.n m
  let den := σ*‖prefixVec a.n m‖
  let z := ((K : ℝ)-a.p*m)/den
  let q := error m/den
  let Bad := bridgeBad a σ error ∪ {x | x.1 ∉ Window.slice a.n a.d}
  let score (x : Row a.n × Vec a.n) := inner ℝ u x.2
  have hE' : μ.real Bad ≤ e := by
    refine (measureReal_union_le _ _).trans ?_
    linarith only [hE,hSlice]
  have hLo : -Z-h ≤ z-q := by
    change |z+Z|+q ≤ h at hCenter
    linarith only [hCenter,neg_abs_le (z+Z)]
  have hHi : z+q ≤ -Z+h := by
    change |z+Z|+q ≤ h at hCenter
    linarith only [hCenter,le_abs_self (z+Z)]
  have hBracket := coupled_threshold_bracket μ (D := Prod.fst ⁻¹' (block a K : Set (Row a.n)))
    (Bad := Bad) (score := score) (show -Z-h ≤ -Z by linarith only [hh])
    (show -Z ≤ -Z+h by linarith only [hh])
    (fun x hx hScore => (bridge_block_bracket a K hσ hm hmn error x
      (by by_contra hX; exact hx (Or.inr hX)) (fun h => hx (Or.inl h))).1
       (hScore.trans hLo))
    (fun x hx hX => ((bridge_block_bracket a K hσ hm hmn error x
      (by by_contra hX; exact hx (Or.inr hX)) (fun h => hx (Or.inl h))).2 hX).trans hHi)
  have hMass (t : ℝ) : μ.real {x | score x ≤ t} = HalfBound.Phi t :=
    bridge_coupled_halfspace_mass μ hMap u (unitPrefix_norm hm hmn) t
  have hSliver : μ.real {x | score x ∈ Set.Ioc (-Z-h) (-Z+h)} =
      HalfBound.Phi (-Z+h)-HalfBound.Phi (-Z-h) := by
    have he : {x | score x ∈ Set.Ioc (-Z-h) (-Z+h)} =
      {x | score x ≤ -Z+h} \ {x | score x ≤ -Z-h} := by
      ext x
      simp [Set.mem_Ioc,and_comm]
    have hs : {x | score x ≤ -Z-h} ⊆ {x | score x ≤ -Z+h} := fun x hx =>
      (show score x ≤ -Z-h from hx).trans (by linarith only [hh])
    rw [he,measureReal_sdiff hs (measurableSet_le (by fun_prop) measurable_const),hMass,hMass]
  rw [symmDiff_comm]
  exact hBracket.trans (add_le_add hE' (hSliver.trans_le (gaussian_tail_sliver hZ hh hhZ)))

end Window.Recover
