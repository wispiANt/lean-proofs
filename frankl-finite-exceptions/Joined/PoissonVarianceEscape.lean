module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Joined.PoissonClosedTail
public import Joined.SparseQuantileShift

@[expose] public section

/-! The maximization in §5.1 cannot escape to zero threshold, large
threshold, or large squared-jump mass. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

namespace Diffuse

private theorem gaussianReal_half_at_zero :
    gaussianReal 0 1 (Iic 0) = ENNReal.ofReal (1/2) := by
  have h := split_normal_lower_tail_reflection 0
  rw [neg_zero, ← compl_Iic, measureReal_compl measurableSet_Iic] at h
  have hu : (gaussianReal 0 1).real univ = 1 := by simp [measureReal_def]
  have h₁ : (gaussianReal 0 1).real (Iic 0) = 1/2 := by linarith only [h,hu]
  rw [← ofReal_measureReal, h₁]

/-- A positive violation along a sequence forces compact ranges of the
threshold and the squared-jump mass. -/
theorem poisson_violating_sequence_bounded (κ μ : ℕ → Measure ℝ)
    [∀ i, IsFiniteMeasure (κ i)] [∀ i, IsProbabilityMeasure (μ i)]
    (hs : ∀ i, κ i (Icc (-1 : ℝ) 1)ᶜ = 0) (hμ : ∀ i, IsJumpLaw (κ i) (μ i))
    (d : ℕ → ℝ) (hd : ∀ i, 0 < d i) (ε : ℝ) (hε : 0 < ε)
    (hbad : ∀ i, max (Real.exp (-d i)) (1/2) + ε ≤ (μ i).real (Iic (-d i))) :
    ∃ C > 0, ∀ i, (κ i).real univ ≤ C ∧ ε ≤ d i ∧ d i ≤ Real.sqrt (2*C) := by
  let V (i : ℕ) := (κ i).real univ
  have hb : BddAbove (range V) := by
    by_contra hn
    have hf (i : ℕ) : ∃ j, (i : ℝ) ≤ V j := by
      have h := not_bddAbove_iff.mp hn (i : ℝ)
      obtain ⟨_,⟨j,rfl⟩,h⟩ := h
      exact ⟨j,h.le⟩
    choose f hf using hf
    let μ' := fun i => μ (f i)
    let κ' := fun i => κ (f i)
    have : ∀ i, IsProbabilityMeasure (μ' i) := fun i => inferInstanceAs (IsProbabilityMeasure (μ (f i)))
    have : ∀ i, IsFiniteMeasure (κ' i) := fun i => inferInstanceAs (IsFiniteMeasure (κ (f i)))
    have hV : Tendsto (fun i => (κ' i).real univ) atTop atTop :=
      tendsto_atTop_mono hf tendsto_natCast_atTop_atTop
    let P (i : ℕ) : ProbabilityMeasure ℝ :=
      ⟨(μ' i).map (fun x => x/Real.sqrt ((κ' i).real univ)),
        (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩
    let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩
    have hP : Tendsto P atTop (𝓝 G) :=
      poisson_jump_normal_limit κ' μ' (fun i => hs (f i)) (fun i => hμ (f i)) hV
    have hi (i : ℕ) : ENNReal.ofReal ((1/2 : ℝ)+ε) ≤ (P i : Measure ℝ) (Iic 0) := by
      have hh : (1/2 : ℝ)+ε ≤ (μ' i).real (Iic (-d (f i))) :=
        (add_le_add (le_max_right _ _) le_rfl).trans (hbad (f i))
      have hn' : ENNReal.ofReal ((1/2 : ℝ)+ε) ≤ μ' i (Iic (-d (f i))) := by
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal hh
      refine hn'.trans ?_
      change μ' i (Iic (-d (f i))) ≤ Measure.map _ _ _
      rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
      exact measure_mono fun x hx =>
        div_nonpos_of_nonpos_of_nonneg (hx.trans (neg_nonpos.mpr (hd _).le)) (Real.sqrt_nonneg _)
    have hl := le_limsup_of_frequently_le ((Eventually.of_forall hi).frequently :
      ∃ᶠ i in atTop, ENNReal.ofReal (1/2+ε) ≤ (P i : Measure ℝ) (Iic 0))
    have hh := hl.trans (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP isClosed_Iic)
    change ENNReal.ofReal (1/2+ε) ≤ gaussianReal 0 1 (Iic 0) at hh
    rw [gaussianReal_half_at_zero, ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1/2)] at hh
    linarith
  obtain ⟨C,hC⟩ := hb
  refine ⟨max C 1,lt_of_lt_of_le (by norm_num) (le_max_right _ _),fun i => ?_⟩
  have hV : V i ≤ max C 1 := (hC (mem_range_self i)).trans (le_max_left _ _)
  have h₀ : (μ i).real (Iic (-d i)) ≤ 1 := by
    simpa [measureReal_def] using (measureReal_mono (μ := μ i) (subset_univ (Iic (-d i))))
  have ht := Real.add_one_le_exp (-d i)
  have h₁ := (add_le_add (le_max_left (Real.exp (-d i)) (1/2)) (le_refl ε)).trans ((hbad i).trans h₀)
  have h₂ := (add_le_add (le_max_right (Real.exp (-d i)) (1/2)) (le_refl ε)).trans (hbad i)
  have hh : (1/2 : ℝ) ≤ V i/(d i)^2 :=
    (by linarith : (1/2 : ℝ) ≤ 1/2+ε).trans (h₂.trans (poisson_jump_small_tail _ _ (hs i) (hμ i) _ (hd i)))
  have hsq : (d i)^2 ≤ 2*max C 1 := by
    linarith only [(le_div_iff₀ (sq_pos_of_pos (hd i))).mp hh,hV]
  exact ⟨hV,by linarith only [h₁,ht],Real.le_sqrt_of_sq_le hsq⟩

end Diffuse
