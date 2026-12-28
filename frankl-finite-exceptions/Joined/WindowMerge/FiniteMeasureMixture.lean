module

public import Joined.WindowMerge.ContinuousReadShells

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section

theorem measurable_sigma_mk_path {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (i : ι) : Measurable (Sigma.mk i : X i → Sigma X) :=
  measurable_iff_le_map.2 (iInf_le _ i)

theorem measurable_sigma_path_iff {ι Y : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] (f : Sigma X → Y) :
    Measurable f ↔ ∀ i, Measurable (fun x : X i => f ⟨i,x⟩) := by
  constructor
  · intro h i
    exact h.comp (measurable_sigma_mk_path i)
  · intro h s hs
    change MeasurableSet[⨅ i, MeasurableSpace.map (Sigma.mk i) inferInstance] (f ⁻¹' s)
    rw [MeasurableSpace.measurableSet_iInf]
    intro i
    exact h i hs

/-- A finite mixture of experiments whose sample spaces can depend on
the sampled reference state. -/
def finitePathMixture {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (w : ι → ℝ) (μ : ∀ i, Measure (X i)) : Measure (Sigma X) :=
  Measure.sum fun i => scaleContinuousMarks (w i) ((μ i).map (Sigma.mk i))

theorem finite_path_mixture_lintegral {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (w : ι → ℝ) (μ : ∀ i, Measure (X i))
    (f : Sigma X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂finitePathMixture w μ) =
      ∑ i, ENNReal.ofReal (w i)*(∫⁻ z, f ⟨i,z⟩ ∂μ i) := by
  rw [finitePathMixture,lintegral_sum_measure,tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => by
    rw [scaleContinuousMarks,lintegral_smul_measure,lintegral_map hf (measurable_sigma_mk_path i),smul_eq_mul]

theorem finite_path_mixture_prob {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (w : ι → ℝ) (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) :
    IsProbabilityMeasure (finitePathMixture w μ) := by
  refine ⟨?_⟩
  have h := finite_path_mixture_lintegral w μ (fun _ => 1) measurable_const
  simp only [lintegral_const,measure_univ,mul_one,one_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),
    hW,ENNReal.ofReal_one] at h
  exact h

/-- A map applied separately inside each reference state commutes
with the finite mixture. -/
theorem finite_path_mixture_project {ι : Type*} [Fintype ι] {X Y : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (w : ι → ℝ) (μ : ∀ i, Measure (X i)) (f : ∀ i, X i → Y i)
    (hf : ∀ i, Measurable (f i)) :
    MeasurePreserving (fun z : Sigma X => (⟨z.1,f z.1 z.2⟩ : Sigma Y))
      (finitePathMixture w μ) (finitePathMixture w (fun i => (μ i).map (f i))) := by
  let F (z : Sigma X) : Sigma Y := ⟨z.1,f z.1 z.2⟩
  have hF : Measurable F := (measurable_sigma_path_iff _).2 fun i =>
    (measurable_sigma_mk_path i).comp (hf i)
  refine ⟨hF,?_⟩
  unfold finitePathMixture
  rw [Measure.map_sum hF.aemeasurable]
  congr 1
  funext i
  simp only [scaleContinuousMarks,Measure.map_smul _ hF.aemeasurable,
    Measure.map_map hF (measurable_sigma_mk_path i),
    Measure.map_map (measurable_sigma_mk_path i) (hf i)]
  rfl

theorem finite_path_mixture_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') {Y : ι' → Type*} [∀ i, MeasurableSpace (Y i)]
    (w : ι' → ℝ) (μ : ∀ i, Measure (Y i)) :
    MeasurePreserving (fun z : Σ i, Y (e i) => (⟨e z.1,z.2⟩ : Sigma Y))
      (finitePathMixture (w ∘ e) (fun i => μ (e i))) (finitePathMixture w μ) := by
  let F (z : Σ i, Y (e i)) : Sigma Y := ⟨e z.1,z.2⟩
  have hF : Measurable F := (measurable_sigma_path_iff _).2 fun i => measurable_sigma_mk_path (e i)
  refine ⟨hF,?_⟩
  ext s hs
  change (Measure.map F (finitePathMixture (w ∘ e) (fun i => μ (e i)))) s = _
  rw [Measure.map_apply hF hs]
  simp only [finitePathMixture,Measure.sum_apply _ (hF hs),
    Measure.sum_apply _ hs,tsum_fintype,scaleContinuousMarks,smul_apply,smul_eq_mul,
    Measure.map_apply (measurable_sigma_mk_path _) (hF hs),
    Measure.map_apply (measurable_sigma_mk_path _) hs,Function.comp_apply]
  exact Equiv.sum_comp e (fun j => ENNReal.ofReal (w j)*(μ j) ((Sigma.mk j) ⁻¹' s))

theorem finite_path_mixture_project_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') {X : ι → Type*} {Y : ι' → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ j, MeasurableSpace (Y j)]
    (w : ι → ℝ) (w' : ι' → ℝ) (hw : w = w' ∘ e)
    (μ : ∀ i, Measure (X i)) (ν : ∀ j, Measure (Y j))
    (f : ∀ i, X i → Y (e i)) (hf : ∀ i, Measurable (f i))
    (h : ∀ i, (μ i).map (f i) = ν (e i)) :
    MeasurePreserving (fun z : Sigma X => (⟨e z.1,f z.1 z.2⟩ : Sigma Y))
      (finitePathMixture w μ) (finitePathMixture w' ν) := by
  subst w
  have hp := finite_path_mixture_project (w' ∘ e) μ f hf
  simp only [h] at hp
  exact (finite_path_mixture_reindex e w' ν).comp hp

/-- The Gaussian read bound for a finite mixture of reference states.
The displacement tail is taken on the whole experiment. The moment
envelope is averaged over the references at each clip radius. -/
theorem finite_mixture_forward_read_fourth {ι : Type*} [Fintype ι]
    (I : ι → Type*) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (δ κ : ∀ j, I j → ℝ) (w : ι → ℝ)
    (n : ℕ) (hκ : ∀ j i, 0 ≤ κ j i) (hcap : ∀ j i, κ j i*(n:ℝ) ≤ 1)
    (Θ : (Σ j, I j → ℝ) → ℝ) (hΘm : Measurable Θ) (hΘ : ∀ z, Θ z ∈ Set.Icc 0 (n:ℝ))
    (C E c τ : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E) (hc : 0 < c) (hτ : 0 ≤ τ)
    (hP : ∀ u ≥ 0,
      finitePathMixture w (fun j => Measure.pi fun i => continuousMarkLaw (κ j i) n)
        {z | u ≤ |Θ z|} ≤ ENNReal.ofReal (C*Real.exp (-c*u^2)))
    (hM : ∀ i : Fin (n+1),
      (∑ j, ENNReal.ofReal (w j)*(∫⁻ z, continuousEdgePowerSup (δ j) i.val 8 z
        ∂(Measure.pi fun k => continuousMarkLaw (κ j k) i.val))) ≤
        ENNReal.ofReal (E*τ^4*(1+(i.val:ℝ))^12)) :
    (∫⁻ z, ENNReal.ofReal (|continuousForwardError (δ z.1) z.2 (Θ z)|^4)
      ∂finitePathMixture w (fun j => Measure.pi fun i => continuousMarkLaw (κ j i) n)) ≤
      ENNReal.ofReal (Real.sqrt (C*Real.exp c*E)*τ^2 *
        (720*(2/c)^6*Real.exp (2*c)/(1-Real.exp (-c/2)))) := by
  let μ j := Measure.pi fun i => continuousMarkLaw (κ j i) n
  let S (i : Fin (n+1)) (z : Σ j, I j → ℝ) := continuousEdgePowerSup (δ z.1) i.val 8 z.2
  let A (i : Fin (n+1)) (z : Σ j, I j → ℝ) := (S i z).toReal^(1/8:ℝ)
  have hSm (i : Fin (n+1)) : Measurable (S i) := (measurable_sigma_path_iff _).2 fun j =>
    continuous_edge_power_sup_measurable (δ j) i.val (Nat.cast_nonneg _) 8 (by decide)
  have hAm (i : Fin (n+1)) : Measurable (A i) := (hSm i).ennreal_toReal.pow_const _
  have hA8 (i : Fin (n+1)) (z : Σ j, I j → ℝ) : (A i z)^8 = (S i z).toReal := by
    dsimp only [A]
    rw [← Real.rpow_natCast,← Real.rpow_mul ENNReal.toReal_nonneg,
      show ((1/8:ℝ)*(8:ℕ))=1 by norm_num, Real.rpow_one]
  have hSn (i) (z) : S i z ≠ ⊤ := continuous_edge_sup_ne_top (δ z.1) z.2 i.val 8
  have hpoint (i : Fin (n+1)) (z : Σ j, I j → ℝ) (hi : |Θ z| ≤ i.val) :
      |continuousForwardError (δ z.1) z.2 (Θ z)| ≤ A i z := by
    have hθ := hΘ z
    have hθi : Θ z ≤ i.val := (le_abs_self _).trans hi
    have h : ENNReal.ofReal (|continuousForwardError (δ z.1) z.2 (Θ z)|^8) ≤ S i z :=
      le_iSup (fun s : Set.Icc 0 (i.val:ℝ) => ENNReal.ofReal (|continuousForwardError (δ z.1) z.2 s|^8))
        ⟨Θ z,hθ.1,hθi⟩
    have hh := ENNReal.toReal_mono (hSn i z) h
    rw [ENNReal.toReal_ofReal (by positivity),← hA8] at hh
    exact le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (Real.rpow_nonneg ENNReal.toReal_nonneg _) hh
  have hbound (i : Fin (n+1)) :
      (∫⁻ z, ENNReal.ofReal ((A i z)^8) ∂finitePathMixture w μ) ≤
        ENNReal.ofReal (E*τ^4*(1+(i.val:ℝ))^12) := by
    simp only [hA8,ENNReal.ofReal_toReal (hSn _ _)]
    have hi : (i.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    rw [finite_path_mixture_lintegral w μ (S i) (hSm i)]
    refine (Finset.sum_le_sum (fun j _ => mul_le_mul' le_rfl ?_)).trans (hM i)
    exact (continuous_edge_sup_restrict_lintegral (δ j) (κ j) _ _ (hκ j)
      (Nat.cast_nonneg _) hi (hcap j) 8 (by decide)).le
  exact measurable_gaussian_displacement_fourth (finitePathMixture w μ) n Θ
    (fun z t => continuousForwardError (δ z.1) z.2 t) A hΘm hAm
    (fun z => by rw [abs_of_nonneg (hΘ z).1]; exact (hΘ z).2) hpoint C E c τ hC hE hc hτ hP hbound

end
end WindowMerge
