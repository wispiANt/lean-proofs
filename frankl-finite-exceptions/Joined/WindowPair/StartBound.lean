module

public import Joined.WindowMerge.StrictRightMarginal
public import Joined.WindowPair.OrderMean
public import Joined.WindowPair.StartTriple

@[expose] public section

/-! 13.4 for bounded functions of the two paths, and products of finite mixtures. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators ENNReal

attribute [local instance] startLettersMeasurable startLettersSingleton

theorem pi_mixture {ι S X : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [MeasurableSpace X]
    (c : S → ℝ≥0∞) (hc : ∀ s, c s ≠ ∞) (μ : ι → S → Measure X) [∀ i s, IsFiniteMeasure (μ i s)] :
    Measure.pi (fun i => ∑ s, c s • μ i s) =
      ∑ σ : ι → S, (∏ i, c (σ i)) • Measure.pi fun i => μ i (σ i) := by
  haveI (i : ι) (s : S) : IsFiniteMeasure (c s • μ i s) := Measure.smul_finite _ (hc s)
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul,Measure.pi_pi,
    ← prod_mul_distrib]
  exact (Fintype.prod_sum fun i t => c t*μ i t (s i)).symm

theorem triple_finite {Λ : Type*} (v : Λ → ℝ) (κ u : ℝ) (x y z : Λ) :
    IsFiniteMeasure (tripleLaw v κ u x y z) := by
  have hf (p q : ℝ) : IsFiniteMeasure (signedEdgeFire p q u) := by
    unfold signedEdgeFire scaleContinuousMarks
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc 0 u)) := ⟨by simp⟩
    haveI h₁ : IsFiniteMeasure (ENNReal.ofReal p • (volume.restrict (Set.Ioc 0 u)).map
      fun x => (x,u+1)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    haveI h₂ : IsFiniteMeasure (ENNReal.ofReal q • (volume.restrict (Set.Ioc 0 u)).map
      fun x => (u+1,x)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    infer_instance
  unfold tripleLaw continuousSignedEdgesLaw scaleContinuousMarks
  haveI (a : ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac y) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

/-- One triple: the law of the letters at time zero with the signed marks. -/
theorem signed_start_map (v : Fin 3 → ℝ) (κ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (startOneTripleMeasure v κ (-u) u).map (signedStart u) =
      ∑ σ : StartLetters, ENNReal.ofReal (1/6) •
        (tripleLaw v κ u (σ 0) (σ 1) (σ 2)).map fun w => (σ,w) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (signedStart_measurable u),signed_start_lintegral v κ hu hF,
    lintegral_finsetSum_measure]
  refine sum_congr rfl fun σ _ => ?_
  rw [lintegral_smul_measure,lintegral_map hF measurable_prodMk_left,smul_eq_mul]

section Product
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem start_product_mean (w : ι → Fin 3 → ℝ) (κ : ℝ) {u : ℝ} (hu : 0 ≤ u)
    [∀ i, IsFiniteMeasure (startOneTripleMeasure (w i) κ (-u) u)]
    {H : (ι → StartLetters) → (ι → (ℝ × ℝ) × (ℝ × ℝ)) → ℝ} (hH : ∀ σ, Measurable (H σ)) {D : ℝ}
    (hD : ∀ σ x, |H σ x| ≤ D) :
    (∫ y, H (fun i => (signedStart u (y i)).1) (fun i => (signedStart u (y i)).2)
        ∂Measure.pi fun i => startOneTripleMeasure (w i) κ (-u) u) =
      av fun σ : ι → StartLetters => ∫ x, H σ x
        ∂Measure.pi fun i => tripleLaw (w i) κ u (σ i 0) (σ i 1) (σ i 2) := by
  haveI (i : ι) (σ : StartLetters) := triple_finite (w i) κ u (σ 0) (σ 1) (σ 2)
  let K (y : ι → StartLetters × ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ := H (fun i => (y i).1) fun i => (y i).2
  have h₂ : Measurable fun y : ι → StartLetters × ((ℝ × ℝ) × (ℝ × ℝ)) => fun i => (y i).2 :=
    Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  have hK : Measurable K := by
    haveI : MeasurableSingletonClass (ι → StartLetters) := inferInstance
    have h₁ : Measurable fun y : ι → StartLetters × ((ℝ × ℝ) × (ℝ × ℝ)) => fun i => (y i).1 :=
      Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
    exact (measurable_from_prod_countable_right fun σ => hH σ :
      Measurable fun z : (ι → StartLetters) × (ι → (ℝ × ℝ) × (ℝ × ℝ)) => H z.1 z.2).comp
        (h₁.prodMk h₂)
  have hm : Measurable fun y : ι → StartOneTriple => fun i => signedStart u (y i) :=
    Measurable.of_eval fun i => (signedStart_measurable u).comp (measurable_pi_apply i)
  have hc : (Fintype.card (ι → StartLetters) : ℝ) = 6^Fintype.card ι := by
    rw [Fintype.card_fun,Fintype.card_perm,Fintype.card_fin]; norm_num [Nat.factorial]
  haveI (i : ι) : IsFiniteMeasure ((startOneTripleMeasure (w i) κ (-u) u).map (signedStart u)) :=
    Measure.isFiniteMeasure_map _ _
  have hl := Measure.pi_map_pi (μ := fun i => startOneTripleMeasure (w i) κ (-u) u)
    fun i => (signedStart_measurable u).aemeasurable
  change (∫ y : ι → StartOneTriple, K (fun i => signedStart u (y i)) ∂_) = _
  have h₀ := integral_map (μ := Measure.pi fun i => startOneTripleMeasure (w i) κ (-u) u)
    (φ := fun (y : ι → StartOneTriple) i => signedStart u (y i)) (f := K)
    hm.aemeasurable hK.aestronglyMeasurable
  rw [← h₀,hl]
  simp only [signed_start_map _ κ hu]
  rw [pi_mixture _ (fun _ => ENNReal.ofReal_ne_top),integral_finsetSum_measure]
  · unfold av
    rw [sum_div]
    refine sum_congr rfl fun σ _ => ?_
    have hs : Measurable fun x : ι → (ℝ × ℝ) × (ℝ × ℝ) => fun i => (σ i,x i) :=
      Measurable.of_eval fun i => measurable_const.prodMk (measurable_pi_apply i)
    have hp := Measure.pi_map_pi (μ := fun i => tripleLaw (w i) κ u (σ i 0) (σ i 1) (σ i 2))
      (f := fun i (x : (ℝ × ℝ) × (ℝ × ℝ)) => (σ i,x)) fun i => measurable_prodMk_left.aemeasurable
    rw [integral_smul_measure,← hp,integral_map hs.aemeasurable hK.aestronglyMeasurable,
      prod_const,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,hc,card_univ,
      one_div,inv_pow,inv_mul_eq_div]
  · intro σ _
    refine Integrable.smul_measure ?_ (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
    exact Integrable.of_bound hK.aestronglyMeasurable D (Filter.Eventually.of_forall fun y => hD _ _)
end Product

theorem toLp_norm {X : Type*} [MeasurableSpace X] {ν : Measure X} {g : X → ℝ} (hg : MemLp g 2 ν) :
    ‖hg.toLp g‖ = Real.sqrt (∫ x, g x^2 ∂ν) := by
  rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]; simp [sq]

/-- 13.4 for bounded functions of the paths. -/
theorem start_step {T U : Type*} [Nonempty T] [Nonempty U] (n : ℕ) (v : Fin n → Fin 3 → ℝ)
    (t : T → ℝ) (r : U → ℝ) {τ κ L R lo hi : ℝ} (hτ : 0 ≤ τ) (hv : ∀ i a, |v i a| ≤ τ)
    (hκ : 0 ≤ κ) (hL₀ : L ≤ 0) (hR₀ : 0 ≤ R) (he : 4*κ*τ*(R-L) ≤ 1/4096) (hL : L ≤ lo)
    (hlh : lo ≤ hi) (hR : hi ≤ R) (hr₁ : ∀ i, L-lo ≤ r i) (hr₂ : ∀ i, r i ≤ R-hi) (side : Bool)
    (hside : if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i)
    {φ : (T → Fin n → Fin 3) → ℝ} {γ : (U → Fin n → Fin 3) → ℝ} (hφ : Measurable φ)
    (hγ : Measurable γ) {D : ℝ} (hφD : ∀ x, |φ x| ≤ D) (hγD : ∀ x, |γ x| ≤ D) :
    |(∫ x, φ (startPathAStrict t x)*γ (startPathBStrict r hi x) ∂startTripleProduct n v κ L R)-
        ∫ x, φ (startPathAStrict t x)*γ (startPathBStrict r lo x) ∂startTripleProduct n v κ L R| ≤
      80*κ*τ*(hi-lo)*Real.sqrt (∫ x, φ (startPathAStrict t x)^2 ∂startTripleProduct n v κ L R)*
        Real.sqrt (∫ x, γ (startPathBStrict r lo x)^2 ∂startTripleProduct n v κ L R) := by
  have hu (i : Fin n) (e : StartLetters) :
      0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2) :=
    (show 0 ≤ 1-4*κ*τ*(R-L) by linarith).trans
      (start_unmarked_mass_lower (v i) τ κ L R hτ (hv i) hκ hL₀ hR₀ _ _ _)
  have hLR : L ≤ R := hL₀.trans hR₀
  haveI (i : Fin n) := start_one_triple_probability (v i) κ L R hLR hκ (hu i)
  haveI : IsProbabilityMeasure (startTripleProduct n v κ L R) := by
    unfold startTripleProduct; infer_instance
  set μ := startTripleProduct n v κ L R with hμ
  have hA : Measurable (startPathA (n := n) t) := .of_eval fun j => .of_eval fun i =>
    (start_triple_A_measurable (t j)).comp (measurable_pi_apply i)
  have hB (z : ℝ) : Measurable (startPathB (n := n) r z) := .of_eval fun j => .of_eval fun i =>
    (start_triple_B_measurable z (r j)).comp (measurable_pi_apply i)
  have hA' : Measurable (startPathAStrict (n := n) t) := .of_eval fun j => .of_eval fun i =>
    (start_A_strict_measurable (t j)).comp (measurable_pi_apply i)
  have hB' (z : ℝ) : Measurable (startPathBStrict (n := n) r z) := .of_eval fun j =>
    .of_eval fun i => (start_B_strict_measurable z (r j)).comp (measurable_pi_apply i)
  have hJ (z : ℝ) := strict_start_joint_path_law_eq n v t r κ L R z hLR hκ hu
  have eA : μ.map (startPathAStrict (n := n) t) = μ.map (startPathA (n := n) t) := by
    have := congrArg (Measure.map Prod.fst) (hJ lo)
    rwa [Measure.map_map measurable_fst (hA'.prodMk (hB' lo)),
      Measure.map_map measurable_fst (hA.prodMk (hB lo))] at this
  have eB : μ.map (startPathBStrict (n := n) r lo) = μ.map (startPathB (n := n) r lo) := by
    have := congrArg (Measure.map Prod.snd) (hJ lo)
    rwa [Measure.map_map measurable_snd (hA'.prodMk (hB' lo)),
      Measure.map_map measurable_snd (hA.prodMk (hB lo))] at this
  have eR := strict_start_right_marginal n v r κ L R lo hi hκ hu hL hlh hR hr₁ hr₂
  haveI : IsFiniteMeasure (μ.map (startPathA (n := n) t)) := Measure.isFiniteMeasure_map _ _
  haveI : IsFiniteMeasure (μ.map (startPathB (n := n) r lo)) := Measure.isFiniteMeasure_map _ _
  have lφ : MemLp φ 2 (μ.map (startPathA (n := n) t)) :=
    MemLp.of_bound hφ.aestronglyMeasurable D (Filter.Eventually.of_forall hφD)
  have lγ : MemLp γ 2 (μ.map (startPathB (n := n) r lo)) :=
    MemLp.of_bound hγ.aestronglyMeasurable D (Filter.Eventually.of_forall hγD)
  have h := strict_continuous_start_full_path_bound n v t r τ κ L R lo hi hτ hv hκ hL₀ hR₀ he hL
    hlh hR hr₁ hr₂ side hside (lφ.toLp φ) (lγ.toLp γ)
  have aA : ∀ᵐ x ∂μ, (lφ.toLp φ) (startPathAStrict t x) = φ (startPathAStrict t x) :=
    ae_of_ae_map hA'.aemeasurable (p := fun y => (lφ.toLp φ) y = φ y) (by
      rw [eA]; exact lφ.coeFn_toLp)
  have aB₀ : ∀ᵐ x ∂μ, (lγ.toLp γ) (startPathBStrict r lo x) = γ (startPathBStrict r lo x) :=
    ae_of_ae_map (hB' lo).aemeasurable (p := fun y => (lγ.toLp γ) y = γ y) (by
      rw [eB]; exact lγ.coeFn_toLp)
  have aB₁ : ∀ᵐ x ∂μ, (lγ.toLp γ) (startPathBStrict r hi x) = γ (startPathBStrict r hi x) :=
    ae_of_ae_map (hB' hi).aemeasurable (p := fun y => (lγ.toLp γ) y = γ y) (by
      rw [eR,eB]; exact lγ.coeFn_toLp)
  have n₁ : ‖lφ.toLp φ‖ = Real.sqrt (∫ x, φ (startPathAStrict t x)^2 ∂μ) := by
    rw [toLp_norm lφ,← eA,integral_map hA'.aemeasurable (hφ.pow_const 2).aestronglyMeasurable]
  have n₂ : ‖lγ.toLp γ‖ = Real.sqrt (∫ x, γ (startPathBStrict r lo x)^2 ∂μ) := by
    rw [toLp_norm lγ,← eB,
      integral_map (hB' lo).aemeasurable (hγ.pow_const 2).aestronglyMeasurable]
  rw [n₁,n₂] at h
  have i₁ : ∫ x, (lφ.toLp φ) (startPathAStrict t x)*(lγ.toLp γ) (startPathBStrict r hi x) ∂μ =
      ∫ x, φ (startPathAStrict t x)*γ (startPathBStrict r hi x) ∂μ :=
    integral_congr_ae (by filter_upwards [aA,aB₁] with x h₁ h₂; rw [h₁,h₂])
  have i₂ : ∫ x, (lφ.toLp φ) (startPathAStrict t x)*(lγ.toLp γ) (startPathBStrict r lo x) ∂μ =
      ∫ x, φ (startPathAStrict t x)*γ (startPathBStrict r lo x) ∂μ :=
    integral_congr_ae (by filter_upwards [aA,aB₀] with x h₁ h₂; rw [h₁,h₂])
  rw [← i₁,← i₂]
  exact h

end WindowPair
