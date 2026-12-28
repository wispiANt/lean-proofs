module

public import Joined.WindowMerge.RelativeCutoff
public import Joined.WindowMerge.ResetPairLaw

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

theorem mixture_support {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (w : ι → ℝ) (μ : ∀ i, Measure (X i))
    (p : Sigma X → Prop) (hp : ∀ i, ∀ᵐ x ∂μ i, p ⟨i,x⟩) :
    ∀ᵐ x ∂finitePathMixture w μ, p x := by
  unfold finitePathMixture
  rw [Measure.ae_sum_iff]
  intro i
  refine Measure.ae_smul_measure ?_ _
  have he : MeasurableEmbedding (Sigma.mk i : X i → Sigma X) := by
    refine ⟨fun _ _ h => by cases h; rfl,measurable_sigma_mk_path i,?_⟩
    intro s hs
    change MeasurableSet[⨅ j, MeasurableSpace.map (Sigma.mk j) inferInstance] (Sigma.mk i '' s)
    rw [MeasurableSpace.measurableSet_iInf]
    intro j
    change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
    by_cases h : i = j
    · subst j
      rwa [Set.preimage_image_eq _ (show Function.Injective (Sigma.mk i : X i → Sigma X)
        from fun _ _ h => by cases h; rfl)]
    have hz : Sigma.mk j ⁻¹' (Sigma.mk i '' s) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨y,_,hy⟩
      exact h (congrArg Sigma.fst hy)
    rw [hz]
    exact MeasurableSet.empty
  exact he.ae_map_iff.mpr (hp i)

theorem square_loss_probability {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ) (s c : ℝ) (ht : Tendsto τ atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, Integrable (fun x => (X n x)^2) (μ n) ∧
      (∫ x, (X n x)^2 ∂μ n) ≤ 48*τ n*|s|+(582/c)*(τ n)^2*s^2) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => (μ n).real {x | δ < |X n x|}) atTop (𝓝 0) := by
  have hf : Continuous (fun t : ℝ => (48*t*|s|+(582/c)*t^2*s^2)/δ^2) := by fun_prop
  have hu := (hf.tendsto 0).comp ht
  simp [Function.comp_def] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [h] with n hn
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => sq_nonneg (X n x)) hn.1 (δ^2)).trans hn.2)
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)
  intro x hx
  exact (pow_le_pow_left₀ hδ.le (show δ ≤ |X n x| from le_of_lt hx) 2).trans_eq (sq_abs _)

theorem mixture_cutoff_survival {I : Type*} [Fintype I] (n : I → ℕ)
    (w : I → ℝ) (v : (r : I) → Fin (n r+1) → Fin 3 → ℝ) (κ L R a b c d : ℝ)
    (A B : (r : I) → (Fin (n r+1) → Fin 3) → Prop)
    (hLR : L ≤ R) (hκ : 0 ≤ κ)
    (hu : ∀ r i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v r i) κ L R (e 0) (e 1) (e 2))
    (hA : ∀ r, ∀ x y : Fin (n r+1) → Fin 3,
      (∀ i, x i = y i ∨ v r i (x i) < v r i (y i)) → A r x → A r y)
    (hB : ∀ r, ∀ x y : Fin (n r+1) → Fin 3,
      (∀ i, x i = y i ∨ v r i (x i) < v r i (y i)) → B r x → B r y)
    (s t : ℝ) (hs : s ∈ Ioc a b) (ht : t ∈ Ioc c d) :
    let Ω (r : I) := Fin (n r+1) → StartOneTriple
    let ν (r : I) := Measure.pi (fun i => startOneTripleMeasure (v r i) κ L R)
    let ζ := finitePathMixture w ν
    let P (x : Sigma Ω) (u : ℝ) := B x.1 (fun i => startOneTripleBStrict s (x.2 i) u)
    ∀ᵐ x ∂ζ, (s ≤ actualStartCutoff (A x.1) x.2 a b ↔
        A x.1 (fun i => startOneTripleAStrict (x.2 i) s)) ∧
      (t ≤ parentClipCutoff (P x) c d ↔ P x t) := by
  intro Ω ν ζ P
  apply mixture_support
  intro r
  haveI (i : Fin (n r+1)) : IsProbabilityMeasure (startOneTripleMeasure (v r i) κ L R) :=
    start_one_triple_probability _ _ _ _ hLR hκ (hu r i)
  have hg : ∀ᵐ y ∂ν r, ∀ i : Fin (n r+1),
      ((y i).2.1 = tripleThird → v r i ((y i).1 2) < v r i ((y i).1 1)) := by
    rw [Filter.eventually_all]
    exact fun i => (measurePreserving_eval (fun j => startOneTripleMeasure (v r j) κ L R) i).quasiMeasurePreserving.ae
      ((start_strict_gap_ae (v r i) κ L R).mono fun _ h => h.2)
  filter_upwards [hg,shifted_survival_ae (v r) (A r) κ L R a b s hs hLR hκ (hu r) (hA r)]
    with y hy ha
  refine ⟨ha,?_⟩
  apply strict_read_cutoff_iff (fun i => (y i).2.2-s)
    (fun u => B r (fun i => startOneTripleBStrict s (y i) u)) c d t ht
  · exact fun _ _ h => hB r _ _ (fun i => strict_B_antitone _ _ (hy i) _ h)
  intro u hu
  have he' (i : Fin (n r+1)) : (y i).2.2 < s+u ↔ (y i).2.2 < s+t := by
    simpa only [sub_lt_iff_lt_add',add_comm] using hu i
  simp only [startOneTripleBStrict,he']
end
end WindowMerge
