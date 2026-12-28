module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Joined.Recover.GaussianShiftMass
public import Joined.Recover.SectionHighTail

@[expose] public section

open Set Filter Finset MeasureTheory ProbabilityTheory Diffuse
open scoped Topology ENNReal

namespace Window.Recover

private theorem gaussian_shift_tail_limit :
    Tendsto (fun N : ℕ => (gaussianReal 0 1).real {x | (N : ℝ) < |x|}) atTop (𝓝 0) := by
  let A (N : ℕ) : Set ℝ := {x | (N : ℝ) < |x|}
  have hMeas (N : ℕ) : MeasurableSet (A N) := measurableSet_lt measurable_const (by fun_prop)
  have hAnti : Antitone A := by
    intro i j hij x hx
    change (j : ℝ) < |x| at hx
    change (i : ℝ) < |x|
    exact lt_of_le_of_lt (by exact_mod_cast hij) hx
  have hEmpty : (⋂ N, A N) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨N,hN⟩ := exists_nat_gt |x|
    exact (not_lt_of_ge hN.le) (mem_iInter.mp hx N)
  have h := tendsto_measure_iInter_atTop (μ := gaussianReal 0 1)
    (fun N => (hMeas N).nullMeasurableSet) hAnti (by exact ⟨0,measure_ne_top _ _⟩)
  rw [hEmpty,measure_empty] at h
  have hh := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  rw [ENNReal.toReal_zero] at hh
  exact hh.congr fun i => rfl

/-- A vanishing family of typed Gaussian events still has vanishing mass
when the translations are uniformly bounded by one. -/
theorem section_shift_small_mass (s : Sequence) (hs : s.Base) (σ : SectionSpec s)
    (E : ∀ i, EndType (σ.B i) → Set (Vec (σ.middle i))) (hE : ∀ i τ, MeasurableSet (E i τ))
    {f : ℕ → ℕ} (hf : StrictMono f)
    (hH : Tendsto (fun i => ‖σ.translation i‖) atTop (𝓝 0))
    (hM : Tendsto (fun i => σ.mass (f i) (E (f i))) atTop (𝓝 0)) :
    Tendsto (fun i => σ.mass (f i) (fun τ => (fun g => g-σ.translation (f i)) ⁻¹' E (f i) τ))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := ((gaussian_shift_tail_limit.eventually_lt_const (show 0 < ε/2 by positivity))).exists
  let R : ℝ := (N : ℝ)+1
  have hR : 1 ≤ R := by dsimp [R]; linarith only [Nat.cast_nonneg (α := ℝ) N]
  have heR : R-1 = (N : ℝ) := by dsimp [R]; ring
  have hC := hM.const_mul (Real.exp R)
  rw [mul_zero] at hC
  filter_upwards [(hH.comp hf.tendsto_atTop).eventually_lt_const (show 0 < (1 : ℝ) by norm_num),
    hC.eventually_lt_const (show 0 < ε/2 by positivity)] with i hi hSmall
  let j := f i
  let π := endTypeLaw (s.params j) (σ.B j)
  let γ := stdGaussian (Vec (σ.middle j))
  let h := σ.translation j
  let F (τ : EndType (σ.B j)) := (fun g => g-h) ⁻¹' E j τ
  let T := (gaussianReal 0 1).real {x | (N : ℝ) < |x|}
  have hh : ‖-h‖ ≤ 1 := by rw [norm_neg]; exact hi.le
  have hT : T < ε/2 := hN
  haveI := isProbabilityMeasure_endTypeLaw (s.params j) (hs.1 j).1 (σ.B j)
  have hSum : ∑ τ, π.real {τ} = 1 := by rw [sum_measureReal_singleton,coe_univ,probReal_univ]
  have hBound : σ.mass j F ≤ Real.exp R*σ.mass j (E j)+T := by
    unfold SectionSpec.mass
    change (∑ τ, π.real {τ}*γ.real (F τ)) ≤ Real.exp R*(∑ τ, π.real {τ}*γ.real (E j τ))+T
    have hTerm (τ : EndType (σ.B j)) : γ.real (F τ) ≤ Real.exp R*γ.real (E j τ)+T := by
      have ht := gaussian_shift_mass (-h) hh hR (E j τ) (hE j τ)
      rw [heR] at ht
      simpa only [F,sub_eq_add_neg] using ht
    calc
      _ ≤ ∑ τ, π.real {τ}*(Real.exp R*γ.real (E j τ)+T) :=
        sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hTerm τ) measureReal_nonneg
      _ = _ := by
        simp_rw [mul_add]
        rw [sum_add_distrib,← sum_mul,hSum,one_mul,mul_sum]
        congr 1
        apply sum_congr rfl
        intro τ _
        ring
  have hF : 0 ≤ σ.mass j F := by unfold SectionSpec.mass; positivity
  change dist (σ.mass j F) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hF]
  exact hBound.trans_lt (by linarith only [hSmall,hT])

theorem coupled_high_prefix_bound (s : Sequence) {σ : SectionSpec s} (P : SectionPricing s σ)
    (i : ℕ) (ha : (s.params i).Valid) (ν : Measure (Row (s.params i).n × Vec (σ.middle i))) [IsFiniteMeasure ν]
    (hν : σ.coupled i ν) {J : ℕ} (hJ : J ≤ (σ.B i)^2)
    (hMark : ∀ c, highMark (P.marks i) c = if c.1 = false ∧ c.2.val < J then 1 else 0) :
    (sliceMeasure (s.params i)).real {X | X ∈ s.family i ∧
      0 < Window.prefixCount (endCut (s.params i).r (σ.B i) J) X} ≤
      σ.couplingError i ν+
      σ.mass i (fun τ => (fun g => g-σ.translation i) ⁻¹'
          (if 0 < highTypeCount (P.marks i) τ then σ.carrier i τ else ∅)) := by
  classical
  let D : Set (Row (s.params i).n) := {X | X ∈ s.family i ∧
    0 < Window.prefixCount (endCut (s.params i).r (σ.B i) J) X}
  let F (x : Row (s.params i).n × Vec (σ.middle i)) :=
    (rowEndType (s.params i).r (σ.B i) x.1,x.2)
  let E (τ : EndType (σ.B i)) := (fun g => g-σ.translation i) ⁻¹'
    (if 0 < highTypeCount (P.marks i) τ then σ.carrier i τ else ∅)
  let Bad : Set (Row (s.params i).n × Vec (σ.middle i)) :=
    {x | x.1 ∈ s.family i ∧ x.2 ∉ σ.carrier₀ i (F x).1}
  have hE (τ : EndType (σ.B i)) : MeasurableSet (E τ) := by
    unfold E
    apply MeasurableSet.preimage _ (by fun_prop)
    split_ifs
    · exact (section_carrier_closed s σ i τ).measurableSet
    · exact MeasurableSet.empty
  have hType : Measurable (rowEndType (s.params i).r (σ.B i) :
    Row (s.params i).n → EndType (σ.B i)) := Measurable.of_discrete
  have hF : Measurable F := (hType.comp measurable_fst).prodMk measurable_snd
  have hD : ν.real (Prod.fst ⁻¹' D) = (sliceMeasure (s.params i)).real D := by
    simp only [Measure.real,← Measure.map_apply measurable_fst MeasurableSet.of_discrete,hν.1]
  letI := isProbabilityMeasure_endTypeLaw (s.params i) ha (σ.B i)
  have hMass : ν.real (F ⁻¹' typedEvent E) = σ.mass i E := by
    have h : ν.map F = (endTypeLaw (s.params i) (σ.B i)).prod (stdGaussian (Vec (σ.middle i))) := hν.2
    unfold SectionSpec.mass
    simp only [Measure.real,← Measure.map_apply hF (typedEvent_measurable hE),h]
    exact typedEvent_prod_mass _ _ hE
  have hSub : Prod.fst ⁻¹' D ⊆ Bad ∪ F ⁻¹' typedEvent E := by
    intro x hx
    change x.1 ∈ s.family i ∧ 0 < Window.prefixCount (endCut (s.params i).r (σ.B i) J) x.1 at hx
    by_cases hGood : x.2 ∈ σ.carrier₀ i (F x).1
    · apply Or.inr
      have hNot : (F x).1 ≠ none := by
        intro he
        rw [he] at hGood
        simpa [SectionSpec.carrier₀] using hGood
      obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp hNot
      have he := high_mark_cut_count hJ (P.marks i) hMark x.1 q hq
      have hl : highTypeCount (P.marks i) (F x).1 =
          Window.prefixCount (endCut (s.params i).r (σ.B i) J) x.1 := by
        rw [hq]
        exact he
      have ht : 0 < highTypeCount (P.marks i) (F x).1 := by rw [hl]; exact_mod_cast hx.2
      change x.2-σ.translation i ∈ if 0 < highTypeCount (P.marks i) (F x).1
        then σ.carrier i (F x).1 else ∅
      rw [ite_eq_left ht]
      refine ⟨x.2,hGood,0,?_ ,by abel⟩
      exact ⟨Submodule.zero_mem _,Metric.mem_closedBall.mpr (by simp)⟩
    · exact Or.inl ⟨hx.1,hGood⟩
  change (sliceMeasure (s.params i)).real D ≤ ν.real Bad+σ.mass i E
  rw [← hD,← hMass]
  exact (measureReal_mono hSub).trans (measureReal_union_le _ _)

end Window.Recover
