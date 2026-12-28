module

public import Joined.PoissonAttainment
public import Joined.PoissonLawExistence
public import Joined.PoissonVarianceEscape
public import Joined.PoissonWeakLaw

@[expose] public section

/-! Compactness of the maximization in §5.1 once the jump laws are realized. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

noncomputable section

namespace Diffuse

private def advantage (P : ProbabilityMeasure ℝ) (d : ℝ) : ℝ :=
  (P : Measure ℝ).real (Iic (-d)) - poissonThresholdEnvelope d

theorem poisson_positive_advantage_maximizer
    (hexists : ∀ κ : FiniteMeasure ℝ, (κ : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0 →
      ∃ P : ProbabilityMeasure ℝ, IsJumpLaw κ P)
    (κ : FiniteMeasure ℝ) (P : ProbabilityMeasure ℝ) (d : ℝ)
    (hκ : (κ : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0) (hP : IsJumpLaw κ P)
    (hd : 0 < d) (hbad : poissonThresholdEnvelope d < (P : Measure ℝ).real (Iic (-d))) :
    ∃ (κ₀ : FiniteMeasure ℝ) (P₀ : ProbabilityMeasure ℝ) (d₀ : ℝ),
      (κ₀ : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0 ∧ IsJumpLaw κ₀ P₀ ∧ 0 < d₀ ∧
      poissonThresholdEnvelope d₀ < (P₀ : Measure ℝ).real (Iic (-d₀)) ∧
      ∀ (κ' : FiniteMeasure ℝ) (P' : ProbabilityMeasure ℝ) (d' : ℝ),
        (κ' : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0 → IsJumpLaw κ' P' → 0 < d' →
        (P' : Measure ℝ).real (Iic (-d')) - poissonThresholdEnvelope d' ≤
          (P₀ : Measure ℝ).real (Iic (-d₀)) - poissonThresholdEnvelope d₀ := by
  let S : Set ℝ := {u | ∃ (κ' : FiniteMeasure ℝ) (P' : ProbabilityMeasure ℝ) (d' : ℝ),
    (κ' : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0 ∧ IsJumpLaw κ' P' ∧ 0 < d' ∧ u = advantage P' d'}
  have hS : S.Nonempty := ⟨advantage P d,κ,P,d,hκ,hP,hd,rfl⟩
  have hB : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨k,p,e,_,_,_,rfl⟩
    have hp : (p : Measure ℝ).real (Iic (-e)) ≤ 1 := by
      simpa [measureReal_def] using (measureReal_mono (μ := (p : Measure ℝ)) (subset_univ (Iic (-e))))
    have he : 0 ≤ poissonThresholdEnvelope e :=
      (by norm_num : (0:ℝ) ≤ 1/2).trans (le_max_right _ _)
    exact (sub_le_self _ he).trans hp
  let B := sSup S
  have hB₀ : 0 < B := (sub_pos.mpr hbad).trans_le
    (le_csSup hB ⟨κ,P,d,hκ,hP,hd,rfl⟩)
  obtain ⟨a,_,hat,ha⟩ := exists_seq_tendsto_sSup hS hB
  obtain ⟨N,hN⟩ : ∃ N : ℕ, ∀ n ≥ N, B/2 < a n := eventually_atTop.mp
    ((show Tendsto a atTop (𝓝 B) from hat).eventually
      (lt_mem_nhds (show B/2 < B by linarith only [hB₀])))
  let q (n : ℕ) := a (N+n)
  have hq : Tendsto q atTop (𝓝 B) := hat.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_add_left n N) tendsto_id)
  choose K Q D hK hQ hD he using (fun n => ha (N+n))
  have hqeq (n : ℕ) : q n = advantage (Q n) (D n) := he n
  have hv (n : ℕ) : poissonThresholdEnvelope (D n)+B/2 ≤ (Q n : Measure ℝ).real (Iic (-D n)) := by
    have hh := hN (N+n) (by omega)
    change B/2 < q n at hh
    rw [hqeq,advantage] at hh
    linarith
  obtain ⟨C,hC,hcap⟩ := poisson_violating_sequence_bounded
    (fun i => (K i : Measure ℝ)) (fun i => (Q i : Measure ℝ)) hK hQ D hD (B/2)
    (by linarith) hv
  have hcap' (i : ℕ) : (K i).mass ≤ C.toNNReal := by
    exact_mod_cast (by
      rw [Real.coe_toNNReal _ hC.le]
      exact (hcap i).1 : ((K i).mass : ℝ) ≤ (C.toNNReal : ℝ))
  obtain ⟨κ₀,f,hf,hκ₀,hKt⟩ := poisson_jump_measure_subsequence K C.toNNReal hcap' hK
  obtain ⟨d₀,hd₀,g,hg,hDt⟩ := (isCompact_Icc (a := B/2) (b := Real.sqrt (2*C))).isSeqCompact
    (x := D ∘ f) (fun n => (hcap (f n)).2)
  obtain ⟨P₀,hP₀⟩ := hexists κ₀ hκ₀
  let i := f ∘ g
  have hit : Tendsto i atTop atTop := (hf.comp hg).tendsto_atTop
  have hqt := hq.comp hit
  have hK' : Tendsto (K ∘ i) atTop (𝓝 κ₀) := hKt.comp hg.tendsto_atTop
  have hD' : Tendsto (D ∘ i) atTop (𝓝 d₀) := hDt
  have hQ' := poisson_jump_law_weak_limit (K ∘ i) κ₀ (Q ∘ i) P₀ hK'
    (fun n => hK (i n)) hκ₀ (fun n => hQ (i n)) hP₀
  have htail := poisson_moving_tail_limsup (Q ∘ i) P₀ (fun n => -D (i n)) (-d₀) hQ' hD'.neg
  have heCont : Continuous poissonThresholdEnvelope := by unfold poissonThresholdEnvelope; fun_prop
  have htR : Tendsto (fun n => (Q (i n) : Measure ℝ).real (Iic (-D (i n)))) atTop
      (𝓝 (B+poissonThresholdEnvelope d₀)) := by
    have h := hqt.add (heCont.continuousAt.tendsto.comp hD')
    convert h using 1
    funext n
    simp only [Function.comp_apply,hqeq,advantage,sub_add_cancel]
  have hlimit := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htR
  have hPmax : B+poissonThresholdEnvelope d₀ ≤ (P₀ : Measure ℝ).real (Iic (-d₀)) := by
    have hlim : Tendsto (fun n => (Q (i n) : Measure ℝ) (Iic (-D (i n)))) atTop
        (𝓝 (ENNReal.ofReal (B+poissonThresholdEnvelope d₀))) := by
      change Tendsto (fun n => ENNReal.ofReal ((Q (i n) : Measure ℝ).real (Iic (-D (i n))))) atTop
        (𝓝 (ENNReal.ofReal (B+poissonThresholdEnvelope d₀))) at hlimit
      have he (n : ℕ) : ENNReal.ofReal ((Q (i n) : Measure ℝ).real (Iic (-D (i n)))) =
          (Q (i n) : Measure ℝ) (Iic (-D (i n))) := ofReal_measureReal (measure_ne_top _ _)
      simpa only [he] using hlimit
    change (atTop.limsup fun n => (Q (i n) : Measure ℝ) (Iic (-D (i n)))) ≤
      (P₀ : Measure ℝ) (Iic (-d₀)) at htail
    rw [hlim.limsup_eq] at htail
    rw [← ofReal_measureReal] at htail
    exact (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp htail
  refine ⟨κ₀,P₀,d₀,hκ₀,hP₀,(by linarith [hd₀.1]),(by linarith),?_⟩
  intro K' Q' D' hK' hQ' hD'
  have h : advantage Q' D' ≤ B := le_csSup hB ⟨K',Q',D',hK',hQ',hD',rfl⟩
  dsimp [advantage] at h
  linarith

/-- A positive violation of the comparison attains its maximum over
all squared-jump measures and all positive thresholds. -/
theorem poisson_positive_advantage_is_attained
    (κ : FiniteMeasure ℝ) (P : ProbabilityMeasure ℝ) (d : ℝ)
    (hκ : (κ : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0) (hP : IsJumpLaw κ P)
    (hd : 0 < d) (hbad : max (Real.exp (-d)) (1/2) < (P : Measure ℝ).real (Iic (-d))) :
    ∃ (κ₀ : FiniteMeasure ℝ) (P₀ : ProbabilityMeasure ℝ) (d₀ : ℝ),
      (κ₀ : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0 ∧ IsJumpLaw κ₀ P₀ ∧ 0 < d₀ ∧
      max (Real.exp (-d₀)) (1/2) < (P₀ : Measure ℝ).real (Iic (-d₀)) ∧
      ∀ (κ' : FiniteMeasure ℝ) (P' : ProbabilityMeasure ℝ) (d' : ℝ),
        (κ' : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0 → IsJumpLaw κ' P' → 0 < d' →
        (P' : Measure ℝ).real (Iic (-d')) - max (Real.exp (-d')) (1/2) ≤
          (P₀ : Measure ℝ).real (Iic (-d₀)) - max (Real.exp (-d₀)) (1/2) := by
  exact poisson_positive_advantage_maximizer (fun k hk => poisson_jump_law_exists k hk) κ P d hκ hP hd hbad

end Diffuse
