module

public import Joined.Recover.BoundedWidthBlockLimit

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace Window.Recover

set_option maxHeartbeats 650000 in
/-- The lower benchmark (7.3) uses the star and one fixed pure block
chosen before taking the row limit. -/
theorem bounded_width_lower_benchmark (s : Sequence) (hs : s.Base) {lam₀ : ℝ}
    (hCase : CaseS s lam₀) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      max (Real.exp (-lam₀)) (1/2)-ε ≤ sliceFamilyMass (s.params i) (s.family i) := by
  intro ε hε
  have hlam : 0 < lam₀ := by linarith only [hCase.1]
  have hLimit := poisson_benchmark_limit hlam
  obtain ⟨K,hK⟩ := (hLimit.eventually (lt_mem_nhds (show 1/2-ε/2 < 1/2 by
    linarith only [hε]))).exists
  let Po (J : ℕ) := (poissonMeasure (⟨(J : ℝ)+lam₀,by positivity⟩ : ℝ≥0)).real (Set.Iic J)
  have hPo0 : Po 0 = Real.exp (-lam₀) := by
    let rate : ℝ≥0 := ⟨(0 : ℝ)+lam₀,by positivity⟩
    dsimp only [Po]
    simp only [Nat.cast_zero]
    change (poissonMeasure rate).real (Set.Iic 0) = _
    rw [show Set.Iic (0 : ℕ) = {0} by ext x; simp, poissonMeasure_real_singleton rate 0]
    change Real.exp (-(0+lam₀))*((0+lam₀)^0)/((0 : ℕ).factorial : ℝ)=_
    simp
  have hlimit0 := bounded_width_block_limit s hs hCase 0
  change Tendsto (fun i => sliceFamilyMass (s.params i) (block (s.params i) 0))
    atTop (𝓝 (Po 0)) at hlimit0
  rw [hPo0] at hlimit0
  have hlimitK := bounded_width_block_limit s hs hCase K
  change Tendsto (fun i => sliceFamilyMass (s.params i) (block (s.params i) K))
    atTop (𝓝 (Po K)) at hlimitK
  change 1/2-ε/2 < Po K at hK
  obtain ⟨_,hD,hM,_,_,_⟩ := bounded_width_rates s hs hCase K
  have hmN := (bounded_width_rates s hs hCase K).2.2.2.2.1
  filter_upwards [hlimit0.eventually (lt_mem_nhds (show Real.exp (-lam₀)-ε < Real.exp (-lam₀)
      by linarith only [hε])),
    hlimitK.eventually (lt_mem_nhds (show 1/2-ε < Po K by linarith only [hK,hε])),
    hmN.eventually_lt_const (show (0 : ℝ)<1 by norm_num),
    hD.eventually (eventually_ge_atTop 1)] with i h₀ h₁ hmN hD
  let a := s.params i
  let D := s.family i
  obtain ⟨ha,_,_,_,_,hAdm,hDom⟩ := hs.1 i
  have hSlice : D ⊆ Window.slice a.n a.d := fun X hX => mem_slice.mpr (hAdm.1 X hX)
  have hCard (J : ℕ) (hJ : width a J ≤ a.n) :
      sliceFamilyMass a (block a J) ≤ sliceFamilyMass a D := by
    rw [slice_measure_card a (block a J) (filter_subset _ _), slice_measure_card a D hSlice]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hDom J hJ) (Nat.cast_nonneg _)
  have ht : width a 0 ≤ a.n := by
    have h : a.t+a.d ≤ a.n := ha.2.2
    unfold width
    omega
  have hn' : (0 : ℝ) < a.n := (bounded_width_rate_geometry s hs i).1
  have hm : width a K ≤ a.n := by
    have h := (div_lt_one hn').mp hmN
    exact_mod_cast h.le
  rw [← max_sub_sub_right]
  exact max_le (h₀.le.trans (hCard 0 ht)) (h₁.le.trans (hCard K hm))

end Window.Recover
