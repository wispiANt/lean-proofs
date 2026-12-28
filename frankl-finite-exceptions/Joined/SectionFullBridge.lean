module

public import Joined.SectionRetainedSlice

@[expose] public section

/-! The quantitative typed bridge on the original fixed-size row. -/

open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

set_option maxHeartbeats 1500000 in
theorem section_full_bridge :
    ∃ C > 0, ∀ (n d r B : ℕ), 8 ≤ r → 0 < n → 0 < d → d ≤ n →
      32*B ≤ d → 4*B*r ≤ n →
      1/(r:ℝ) ≤ (d:ℝ)/n → (d:ℝ)/n ≤ (3/2)/(r:ℝ) →
      ∀ (x : ℝ), 1 ≤ x →
      ∀ {T : Type} [Fintype T] [DecidableEq T] [MeasurableSpace T] [DiscreteMeasurableSpace T]
        (type : Finset (Fin (2*B*r)) → T) (j : T → ℕ) (discard : Finset T),
        (∀ τ ∉ discard, j τ ≤ 4*B ∧ ∀ U, type U = τ → U.card = j τ) →
        let M := n-2*B*r
        let A := ((univ : Finset (Fin (2*B*r) ⊕ Fin M)).powersetCard d)
        ∃ (hA : A.Nonempty)
          (μ : Measure (T × Finset (Fin (2*B*r) ⊕ Fin M) × Vec M)),
          let π := sectionFiberPMF A hA (fun X => type X.toLeft)
          let σ := Real.sqrt (((d:ℝ)/n)*(1-(d:ℝ)/n))
          IsProbabilityMeasure μ ∧
          μ.map (fun z => z.2.1) = Measure.uniformOfFinset A ∧
          μ.map (fun z => (z.1,z.2.2)) = π.toMeasure.prod (stdGaussian (Vec M)) ∧
          μ {z | type z.2.1.toLeft ≠ z.1} = 0 ∧
          μ.real {z | ∃ y ≤ M,
            C*(x+1+bridgeEdgeLog M r y) <
              |centeredPrefix z.2.1.toRight (((d-j z.1:ℕ):ℝ)/M) y -
                σ*⟪prefixVec M y,z.2.2⟫|} ≤
            π.toMeasure.real discard+C*Real.exp (-x)+4096*(B:ℝ)^2/d := by
  classical
  obtain ⟨C,hC,hBridge⟩ := section_conditional_bridge
  refine ⟨C,hC,?_⟩
  intro n d r B hr hn hd hdn hBd hEnds hp₀ hp₁ x hx T _ _ _ _ type j discard hType M A
  let a (τ : T) := ((d-j τ:ℕ):ℝ)/M
  let σ := Real.sqrt (((d:ℝ)/n)*(1-(d:ℝ)/n))
  let γ := stdGaussian (Vec M)
  let b := C*Real.exp (-x)+4096*(B:ℝ)^2/d
  have hb : 0 ≤ b := by unfold b; positivity
  have hEnd : 2*B*r ≤ n :=
    (Nat.mul_le_mul_right r (Nat.mul_le_mul_right B (by decide : 2 ≤ 4))).trans hEnds
  have hA : A.Nonempty := by
    apply (powersetCard_nonempty.mpr ?_)
    rw [card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le]
    · exact hdn
    · exact hEnd
  let Bad (τ : T) : Set (Finset (Fin (2*B*r) ⊕ Fin M) × Vec M) :=
    {z | ∃ y ≤ M, C*(x+1+bridgeEdgeLog M r y) <
      |centeredPrefix z.1.toRight (a τ) y-σ*⟪prefixVec M y,z.2⟫|}
  have hBad (τ : T) : MeasurableSet (Bad τ) := by
    have he : Bad τ = ⋃ y ∈ Set.Iic M,
        {z : Finset (Fin (2*B*r) ⊕ Fin M) × Vec M |
          C*(x+1+bridgeEdgeLog M r y) <
            |centeredPrefix z.1.toRight (a τ) y-σ*⟪prefixVec M y,z.2⟫|} := by
      ext z
      simp [Bad]
    rw [he]
    refine MeasurableSet.biUnion (Set.to_countable _) fun y _ => ?_
    have hm : Measurable (fun z : Finset (Fin (2*B*r) ⊕ Fin M) × Vec M =>
        centeredPrefix z.1.toRight (a τ) y) :=
      (Measurable.of_discrete : Measurable
        (fun U : Finset (Fin (2*B*r) ⊕ Fin M) => centeredPrefix U.toRight (a τ) y)).comp measurable_fst
    have hmg : Measurable (fun z : Finset (Fin (2*B*r) ⊕ Fin M) × Vec M =>
        σ*⟪prefixVec M y,z.2⟫) := by fun_prop
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm.sub hmg))
  have hRetained (τ : T) (hτ : τ ∉ discard) (hF : (A.filter fun X => type X.toLeft = τ).Nonempty) :
      ∃ ν : Measure (Finset (Fin (2*B*r) ⊕ Fin M) × Vec M), ν.map Prod.fst = Measure.uniformOfFinset (A.filter fun X => type X.toLeft = τ) ∧
        ν.map Prod.snd = γ ∧ ν (Bad τ) ≤ ENNReal.ofReal b := by
    obtain ⟨hj,hT⟩ := hType τ hτ
    have hjd : j τ ≤ d := by omega
    obtain ⟨ν,hν₀,hν₁,hνB⟩ := hBridge n d r B (j τ) hr hn hd hj hBd hEnds hp₀ hp₁
    obtain ⟨μ,hμP,hμ₀,hμ₁,hMid⟩ :=
      section_lift_typed_row type τ hjd hT hF ν hν₀ hν₁
    refine ⟨μ,hμ₀,hμ₁,?_⟩
    let Bad' : Set (Finset (Fin M) × Vec M) := {z | ∃ y ≤ M, C*(x+1+bridgeEdgeLog M r y) <
        |centeredPrefix z.1 (a τ) y-σ*⟪prefixVec M y,z.2⟫|}
    let g (z : Finset (Fin (2*B*r) ⊕ Fin M) × Vec M) := (z.1.toRight,z.2)
    have hg : Measurable g :=
      ((Measurable.of_discrete : Measurable (Finset.toRight : Finset (Fin (2*B*r) ⊕ Fin M) → Finset (Fin M))).comp
        measurable_fst).prodMk measurable_snd
    have hBad' : MeasurableSet Bad' := by
      have hEq : Bad' = ⋃ y ∈ Set.Iic M, {z : Finset (Fin M) × Vec M |
          C*(x+1+bridgeEdgeLog M r y) < |centeredPrefix z.1 (a τ) y-σ*⟪prefixVec M y,z.2⟫|} := by
        ext z
        simp [Bad']
      rw [hEq]
      refine MeasurableSet.biUnion (Set.to_countable _) fun y _ => ?_
      have hm : Measurable (fun z : Finset (Fin M) × Vec M =>
          centeredPrefix z.1 (a τ) y) :=
        (Measurable.of_discrete : Measurable
          (fun U : Finset (Fin M) => centeredPrefix U (a τ) y)).comp measurable_fst
      have hmg : Measurable (fun z : Finset (Fin M) × Vec M =>
          σ*⟪prefixVec M y,z.2⟫) := by fun_prop
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm.sub hmg))
    have hμ : μ (Bad τ) = ν Bad' := by
      change μ (g ⁻¹' Bad') = _
      rw [← Measure.map_apply hg hBad',show μ.map g = ν from hMid]
    rw [hμ]
    haveI : IsProbabilityMeasure ν := bridge_joint_probability _ hν₁
    have ht : ν.real Bad' ≤ b := hνB x hx
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
      (by rw [ENNReal.toReal_ofReal hb]; exact ht)
  obtain ⟨μ,hμP,hμ₀,hμ₁,hμT,hμB⟩ :=
    section_typed_joint_bad_coupling A hA (fun X => type X.toLeft) discard Bad hBad
      (ENNReal.ofReal b) ENNReal.ofReal_ne_top hRetained
  refine ⟨hA,μ,hμP,hμ₀,hμ₁,hμT,?_⟩
  rw [ENNReal.toReal_ofReal hb] at hμB
  change μ.real {z | z.2 ∈ Bad z.1} ≤ _
  linarith only [hμB]

end Diffuse
