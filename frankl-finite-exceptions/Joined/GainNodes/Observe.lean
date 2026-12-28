module

public import Joined.GainNodes.PairSide

@[expose] public section

/-! The probability, given the paths, that the split sum of two rows of a test `f` is at least `z`
and that the union at `z` lies in a family of sets. -/

open MeasureTheory Finset WindowMerge WindowPair Filter
open scoped BigOperators ENNReal Topology

namespace GainNodes
noncomputable section
attribute [local instance] finsetMeasurable

variable {N : ℕ} {R z : ℝ} {f : Finset (Fin N) → ℝ} {E : Finset (Fin N) → Prop}

/-- The probability that the second row, started at `t`, survives until `z`. -/
def splitRead (R z : ℝ) (f : Finset (Fin N) → ℝ) (Y : Path N) (t : ℝ) : ℝ :=
  if z+R ≤ t then 1 else if z-R ≤ t then f (Y t) else 0

theorem splitRead_mem (h : ∀ U, 0 ≤ f U ∧ f U ≤ 1) (Y : Path N) (t : ℝ) :
    0 ≤ splitRead R z f Y t ∧ splitRead R z f Y t ≤ 1 := by
  unfold splitRead
  split_ifs
  · exact ⟨zero_le_one,le_rfl⟩
  · exact h _
  · exact ⟨le_rfl,zero_le_one⟩

/-- The probability of the split and of the family. -/
def splitObs (E : Finset (Fin N) → Prop) (R z : ℝ) (f : Finset (Fin N) → ℝ) (X Y : Path N) : ℝ :=
  open Classical in (if E (X 0 ∪ Y 0) then 1 else 0)*
    ∫ θ, splitRead R z f Y (cutoff R f θ X) ∂coinLaw

/-- The probability of the family alone. -/
def unionObs (E : Finset (Fin N) → Prop) (X Y : Path N) : ℝ :=
  open Classical in if E (X 0 ∪ Y 0) then 1 else 0

/-- A path without jumps just before a time is measurable in the time and the point. -/
theorem left_measurable {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Path N}
    (hY : ∀ s, Measurable fun ω => Y ω s) (hl : ∀ ω, LeftCont (Y ω)) (f : Finset (Fin N) → ℝ) :
    Measurable fun p : Ω × ℝ => f (Y p.1 p.2) := by
  let t (n : ℕ) (s : ℝ) : ℝ := (⌈((n:ℝ)+1)*s⌉-1)/((n:ℝ)+1)
  refine measurable_of_tendsto_metrizable (f := fun n (p : Ω × ℝ) => f (Y p.1 (t n p.2)))
    (fun n => ?_) (tendsto_pi_nhds.mpr fun p => ?_)
  · have h₁ : Measurable fun q : Ω × ℤ => f (Y q.1 ((q.2-1)/((n:ℝ)+1))) :=
      measurable_from_prod_countable_left fun m =>
        (measurable_of_finite f).comp (hY (((m:ℝ)-1)/((n:ℝ)+1)))
    exact h₁.comp (measurable_fst.prodMk
      (Int.measurable_ceil.comp (measurable_const.mul measurable_snd)))
  · have h₂ (n : ℕ) : p.2-1/((n:ℝ)+1) ≤ t n p.2 ∧ t n p.2 ≤ p.2 := by
      have hn : (0:ℝ) < n+1 := by positivity
      have h₃ := Int.le_ceil (((n:ℝ)+1)*p.2)
      have h₄ := Int.ceil_lt_add_one (((n:ℝ)+1)*p.2)
      constructor
      · rw [le_div_iff₀ hn,sub_mul,div_mul_cancel₀ _ hn.ne']; linarith
      · rw [div_le_iff₀ hn]; linarith
    have h₅ : Tendsto (fun n => t n p.2) atTop (𝓝[≤] p.2) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (h₂ n).2⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds (fun n => (h₂ n).1)
        fun n => (h₂ n).2
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h₅.eventually (hl p.1 p.2)] with n hn
    rw [hn]

theorem splitRead_measurable {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → Path N}
    (hY : ∀ s, Measurable fun ω => Y ω s) (hl : ∀ ω, LeftCont (Y ω)) (f : Finset (Fin N) → ℝ) :
    Measurable fun p : Ω × ℝ => splitRead R z f (Y p.1) p.2 :=
  Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_const
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) (left_measurable hY hl f)
      measurable_const)

theorem unionObs_obs (hR : 0 ≤ R) (E : Finset (Fin N) → Prop) : Obs R (unionObs E) where
  meas X Y hX hY _ _ := by
    classical
    exact (measurable_of_finite fun p : Finset (Fin N) × Finset (Fin N) =>
      if E (p.1 ∪ p.2) then (1:ℝ) else 0).comp ((hX 0).prodMk (hY 0))
  nonneg X Y := by unfold unionObs; split_ifs <;> norm_num
  le_one X Y := by unfold unionObs; split_ifs <;> norm_num
  congr X Y X' Y' hX hY := by
    have h₀ : (0:ℝ) ∈ Set.Icc (-R) R := ⟨by linarith,hR⟩
    unfold unionObs; rw [hX 0 h₀,hY 0 h₀]

theorem splitObs_obs (hR : 0 ≤ R) (h : ∀ U, 0 ≤ f U ∧ f U ≤ 1) (E : Finset (Fin N) → Prop) (z : ℝ) :
    Obs R (splitObs E R z f) where
  meas {Ω} _ X Y hX hY lX lY := by
    refine ((unionObs_obs hR E).meas X Y hX hY lX lY).mul ?_
    have h₁ : Measurable fun p : Ω × ℝ => cutoff R f p.2 (X p.1) :=
      cutoff_measurable hR f measurable_snd (fun s => (hX s).comp measurable_fst) fun p => lX p.1
    have h₂ : Measurable fun p : Ω × ℝ => splitRead R z f (Y p.1) (cutoff R f p.2 (X p.1)) :=
      (splitRead_measurable hY lY f).comp (measurable_fst.prodMk h₁)
    exact h₂.stronglyMeasurable.integral_prod_right.measurable
  nonneg X Y := mul_nonneg ((unionObs_obs hR E).nonneg X Y)
    (integral_nonneg fun θ => (splitRead_mem h _ _).1)
  le_one X Y := by
    refine mul_le_one₀ ((unionObs_obs hR E).le_one X Y)
      (integral_nonneg fun θ => (splitRead_mem h _ _).1) ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun θ => (splitRead_mem h _ _).1)
      (integrable_const 1) (Eventually.of_forall fun θ => (splitRead_mem h _ _).2)).trans ?_
    simp
  congr X Y X' Y' hX hY := by
    refine congrArg₂ (· * ·) ((unionObs_obs hR E).congr X Y X' Y' hX hY) ?_
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    have h₁ : cutoff R f θ X = cutoff R f θ X' := cutoff_congr hX
    change splitRead R z f Y (cutoff R f θ X) = splitRead R z f Y' (cutoff R f θ X')
    rw [h₁]
    unfold splitRead
    rw [hY _ (cutoff_mem hR f θ X')]

/-- Two probabilities on the line with the same tails. -/
theorem tails_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ s, μ.real (Set.Ici s) = ν.real (Set.Ici s)) : μ = ν := by
  refine Measure.ext_of_Ici _ _ fun s => ?_
  have := h s
  unfold Measure.real at this
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp this

theorem coin_real {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) : coinLaw.real {θ | θ ≤ a} = a := by
  unfold coinLaw Measure.real
  change ((volume.restrict (Set.Ioc 0 1)) (Set.Iic a)).toReal = a
  rw [Measure.restrict_apply measurableSet_Iic]
  have : Set.Iic a ∩ Set.Ioc 0 1 = Set.Ioc 0 a := by
    ext θ; simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Ioc]
    constructor
    · rintro ⟨a,b,c⟩; exact ⟨b,a⟩
    · rintro ⟨a,b⟩; exact ⟨b,a,b.trans h₁⟩
  rw [this,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal h₀]

/-- A finite coin over tests with mean `f` reads the first row as the uniform coin does. -/
theorem coin_read {C : Type*} [Fintype C] {α : C → ℝ} (h₀ : ∀ q, 0 ≤ α q) (h₁ : ∑ q, α q = 1)
    (hR : 0 ≤ R) (h : ∀ U, 0 ≤ f U ∧ f U ≤ 1) {X : Path N} (hX : LeftCont X) (T : C → ℝ)
    (hT : ∀ q, T q ∈ Set.Icc (-R) R) (F : C → ℝ → Prop) [∀ q s, Decidable (F q s)]
    (hF : ∀ q, ∀ s ∈ Set.Ioc (-R) R, s ≤ T q ↔ F q s)
    (hm : ∀ s ∈ Set.Icc (-R) R, ∑ q, α q*(if F q s then 1 else 0) = f (X s))
    (hf : ∀ θ, ∀ s ∈ Set.Ioc (-R) R, s ≤ cutoff R f θ X ↔ θ ≤ f (X s)) {b : ℝ → ℝ}
    (hb : Measurable b) :
    ∑ q, α q*b (T q) = ∫ θ, b (cutoff R f θ X) ∂coinLaw := by
  classical
  let μ : Measure ℝ := ∑ q, ENNReal.ofReal (α q) • Measure.dirac (T q)
  have hc : Measurable fun θ => cutoff R f θ X :=
    cutoff_measurable hR f measurable_id (fun s => measurable_const) fun _ => hX
  let ν : Measure ℝ := coinLaw.map fun θ => cutoff R f θ X
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hμ (S : Set ℝ) (hS : MeasurableSet S) :
      μ S = ENNReal.ofReal (∑ q, α q*(if T q ∈ S then 1 else 0)) := by
    rw [Measure.finsetSum_apply,ENNReal.ofReal_sum_of_nonneg fun q _ =>
      mul_nonneg (h₀ q) (by split_ifs <;> norm_num)]
    refine sum_congr rfl fun q _ => ?_
    rw [Measure.smul_apply,Measure.dirac_apply' _ hS,smul_eq_mul]
    by_cases hq : T q ∈ S <;> simp [hq]
  haveI : IsProbabilityMeasure μ := ⟨by rw [hμ _ .univ]; simp [h₁]⟩
  have e : μ = ν := by
    refine tails_eq fun s => ?_
    have e₁ : μ.real (Set.Ici s) = ∑ q, α q*(if s ≤ T q then 1 else 0) := by
      unfold Measure.real
      rw [hμ _ measurableSet_Ici,ENNReal.toReal_ofReal (sum_nonneg fun q _ =>
        mul_nonneg (h₀ q) (by split_ifs <;> norm_num))]
      rfl
    have e₂ : ν.real (Set.Ici s) = coinLaw.real {θ | s ≤ cutoff R f θ X} :=
      map_measureReal_apply hc measurableSet_Ici
    rw [e₁,e₂]
    by_cases hs₁ : s ≤ -R
    · have : {θ | s ≤ cutoff R f θ X} = Set.univ :=
        Set.eq_univ_of_forall fun θ => hs₁.trans (cutoff_mem hR f θ X).1
      rw [this,probReal_univ]
      exact (sum_congr rfl fun q _ => by rw [ite_eq_left (hs₁.trans (hT q).1),mul_one]).trans h₁
    by_cases hs₂ : s ≤ R
    · have hs : s ∈ Set.Ioc (-R) R := ⟨not_le.mp hs₁,hs₂⟩
      simp only [hf _ s hs,hF _ s hs]
      rw [coin_real (h _).1 (h _).2]
      exact hm s ⟨hs.1.le,hs.2⟩
    · have : {θ | s ≤ cutoff R f θ X} = ∅ :=
        Set.eq_empty_of_forall_notMem fun θ hθ => hs₂ (le_trans hθ (cutoff_mem hR f θ X).2)
      rw [this,measureReal_empty]
      exact sum_eq_zero fun q _ => by rw [ite_eq_right fun k => hs₂ (k.trans (hT q).2),mul_zero]
  rw [← integral_map hc.aemeasurable hb.aestronglyMeasurable]
  change _ = ∫ x, b x ∂ν
  rw [← e,integral_finsetSum_measure fun q _ => (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun q _ => ?_
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (h₀ q),smul_eq_mul]

end
end GainNodes
