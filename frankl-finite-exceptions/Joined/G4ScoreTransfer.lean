module

public import Joined.G4ClippedLimit
public import Joined.G4SignAgreement

@[expose] public section

/-! Pulling a clipped score back through the exact row coupling. -/

open Filter Set MeasureTheory ProbabilityTheory Finset
open scoped Topology RealInnerProductSpace symmDiff

noncomputable section

namespace Diffuse

theorem G4_score_transfer (s : Window.Sequence) (hs : s.Base) (C : ℝ) (hC : 0 ≤ C)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop)
    (μ : (i : ℕ) → Measure (Finset (Fin (s.params i).n) × Vec (s.params i).n))
    (v : (i : ℕ) → Vec (s.params i).n)
    (hCoupled : ∀ᶠ i in atTop, let a := s.params i
        IsUniformSlice (k := a.d) ((μ i).map Prod.fst) ∧
        (μ i).map Prod.snd = stdGaussian (Vec a.n) ∧
        ∀ x ≥ 1, (μ i) {z | ∃ j ≤ a.n, C*(x+bridgeEdgeLog a.n a.r j) <
          |bridgeError a.p z.1 z.2 j|} ≤ ENNReal.ofReal (C*Real.exp (-x)))
    (hv : ∀ᶠ i in atTop, ‖v i‖ = 1 ∧ Antitone (v i).ofLp)
    (hClip : Tendsto (fun i => ‖g4ClipScore (s.params i) (v i)-v i‖) atTop (𝓝 0)) :
    Tendsto (fun i => (μ i).real
      ((Prod.fst ⁻¹' {X | 0 ≤ -Window.score (g4ClipScore (s.params i) (v i)).ofLp X}) ∆
        (Prod.snd ⁻¹' g4Halfspace (-v i) 0))) atTop (𝓝 0) := by
  let w (i : ℕ) := g4ClipScore (s.params i) (v i)
  let F (i : ℕ) (X : Finset (Fin (s.params i).n)) := -Window.score (w i).ofLp X/g4Sigma (s.params i)
  let B (i : ℕ) := g4BadBridge C (s.params i) ∪
    (Prod.fst ⁻¹' (↑(slice (s.params i).n (s.params i).d) : Set (Finset (Fin (s.params i).n))))ᶜ
  have hB : Tendsto (fun i => (μ i).real (B i)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' (G4_failure_bound_tendsto s C hLam)
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hCoupled,(G4_log_resolution_tendsto s hLam).eventually_ge_atTop 1] with i hi hx
    let a := s.params i
    letI : IsProbabilityMeasure (μ i) := bridge_joint_probability _ hi.2.1
    letI : IsProbabilityMeasure ((μ i).map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    have hm : (μ i).real (Prod.fst ⁻¹' (↑(slice a.n a.d) : Set (Finset (Fin a.n))))ᶜ = 0 := by
      rw [← preimage_compl,measureReal_def,← Measure.map_apply measurable_fst MeasurableSet.of_discrete,
        measure_compl MeasurableSet.of_discrete (measure_ne_top _ _),hi.1.1,measure_univ,tsub_self]
      rfl
    have hBad : (μ i) (g4BadBridge C a) ≤ ENNReal.ofReal (g4FailureBound C a) := hi.2.2 _ hx
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad
    have hnn : 0 ≤ g4FailureBound C a := mul_nonneg hC (Real.exp_nonneg _)
    rw [ENNReal.toReal_ofReal hnn] at hb
    exact (measureReal_union_le _ _).trans (by rw [hm,add_zero]; exact hb)
  have he : ∀ᶠ i in atTop, ∀ z ∉ B i, |F i z.1-⟪-w i,z.2⟫| ≤ g4PullbackError C (s.params i) := by
    filter_upwards [G4_clip_geometry s hs hLam,G4_sigma_bounds s hs,G4_sampling_rates s hs,hv] with i
      hg hσ hr hi
    intro z hz
    let a := s.params i
    let L := g4ClipLength a
    let x := Real.log (2+(g4Resolution a:ℝ))
    change 0 < L ∧ 2*L ≤ a.n at hg
    have hLg : 0 < L := hg.1
    have hMg : 2*L ≤ a.n := hg.2
    have hSig : 0 < g4Sigma a := hσ.1
    have hr' : (0:ℝ) < a.r := by
      exact_mod_cast (show 0 < a.r from lt_of_lt_of_le (by decide) hr.1)
    have hx : 0 ≤ x := Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans
      (le_add_of_nonneg_right (by positivity)))
    have hXs : z.1 ∈ slice a.n a.d := by
      by_contra hn
      exact hz (Or.inr hn)
    have hX : z.1.card = a.d := (mem_powersetCard.mp hXs).2
    have herr (y : ℕ) (hy : y ≤ a.n) : |bridgeError a.p z.1 z.2 y| ≤
        C*(x+Real.log (2+(min y (a.n-y):ℕ)/(a.r:ℝ))) :=
      le_of_not_gt (fun hb => hz (Or.inl ⟨y,hy,hb⟩))
    have ht := g4_coupled_weighted_score hg.1 hg.2 (v i) hi.2 z.1 hX z.2
      (a.r:ℝ) x C hr' hx hC herr
    dsimp only at ht
    have hl₁ : L-1 < a.n := by omega
    have hl₂ : a.n-L < a.n := by omega
    have hw : w i = centerVector (clipCoefficients (v i) ⟨L-1,hl₁⟩
        ⟨a.n-L,hl₂⟩) := by
      change g4ClipScore a (v i) = _
      unfold g4ClipScore
      rw [dite_eq_left hg]
    have ht' : |Window.score (w i).ofLp z.1-g4Sigma a*⟪w i,z.2⟫| ≤
        2*C*‖v i‖*(x+Real.log (2+(L:ℝ)/(a.r:ℝ))+4)/Real.sqrt (L:ℝ) := by
      rw [hw]
      exact ht

    rw [hi.1,mul_one] at ht'
    have hLS : (L:ℝ)/(a.r:ℝ) = g4Resolution a := by
      dsimp [L,g4ClipLength]
      rw [Nat.cast_mul,mul_comm,mul_div_cancel_right₀ _ hr'.ne']
    rw [hLS,show x+Real.log (2+(g4Resolution a:ℝ)) = 2*x by change x+x = _; ring] at ht'
    have hF : F i z.1-⟪-w i,z.2⟫ =
        -(Window.score (w i).ofLp z.1-g4Sigma a*⟪w i,z.2⟫)/g4Sigma a := by
      change -Window.score (w i).ofLp z.1/g4Sigma a-⟪-w i,z.2⟫ = _
      rw [inner_neg_left]
      field_simp [hSig.ne']
      ring
    rw [hF,abs_div,abs_neg,abs_of_pos hσ.1]
    refine (div_le_div_of_nonneg_right ht' hσ.1.le).trans_eq ?_
    unfold g4PullbackError
    change (2*C*(2*x+4)/Real.sqrt (L:ℝ))/g4Sigma a =
      2*C*(2*x+4)/(g4Sigma a*Real.sqrt (L:ℝ))
    rw [div_div,mul_comm (Real.sqrt _)]
  have hn : Tendsto (fun i => ‖-w i - -v i‖) atTop (𝓝 0) := by
    simpa only [neg_sub_neg,norm_sub_rev,w] using hClip
  have hh := g4_sign_agreement μ (hCoupled.mono fun _ hi => hi.2.1) (fun i => -v i) (fun i => -w i)
    (hv.mono fun _ hi => by simpa only [norm_neg] using hi.1) hn F B hB _
    (G4_pullback_error_tendsto s hs C hC hLam) he
  refine hh.congr' ?_
  filter_upwards [G4_sigma_bounds s hs] with i hi
  have hset : {X | 0 ≤ F i X} = {X | 0 ≤ -Window.score (w i).ofLp X} := by
    ext X
    change (0 ≤ -Window.score (w i).ofLp X/g4Sigma (s.params i)) ↔ _
    rw [le_div_iff₀ hi.1,zero_mul]
    rfl
  rw [hset]

end Diffuse
