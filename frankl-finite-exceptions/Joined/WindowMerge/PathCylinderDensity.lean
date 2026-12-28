module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace WindowMerge

noncomputable section

private theorem isSetAlgebra_path_cylinders {T : Type*} (X : T → Type*)
    [∀ t, MeasurableSpace (X t)] :
    IsSetAlgebra (measurableCylinders X) :=
  ⟨empty_mem_measurableCylinders X, fun _ => compl_mem_measurableCylinders,
    fun _ _ => union_mem_measurableCylinders⟩

/-- Finite readings approximate path events in the measure of their
symmetric difference. The observation times need not be countable. -/
theorem path_cylinders_measure_dense {T : Type*} (X : T → Type*)
    [∀ t, MeasurableSpace (X t)] (μ : Measure (∀ t, X t)) [IsFiniteMeasure μ] :
    μ.MeasureDense (measurableCylinders X) :=
  Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ (isSetAlgebra_path_cylinders X)
    (generateFrom_measurableCylinders (α := X)).symm

theorem path_measure_eq_of_finite_reads {T : Type*} (X : T → Type*)
    [∀ t, MeasurableSpace (X t)] (μ ν : Measure (∀ t, X t)) [IsFiniteMeasure μ]
    (h : ∀ s : Finset T, μ.map s.restrict = ν.map s.restrict) : μ = ν := by
  have hm (s : Finset T) : Measurable (s.restrict (π := X)) :=
    .of_eval fun i => measurable_pi_apply i.val
  have he (s : Finset T) (S : Set (∀ i : s, X i)) (hS : MeasurableSet S) :
      μ (cylinder s S) = ν (cylinder s S) := by
    have hh := congrArg (fun m : Measure (∀ i : s, X i) => m S) (h s)
    rwa [Measure.map_apply (hm s) hS, Measure.map_apply (hm s) hS] at hh
  apply ext_of_generate_finite (measurableCylinders X) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders
  · intro s hs
    obtain ⟨r,S,hS,rfl⟩ := (mem_measurableCylinders s).1 hs
    exact he r S hS
  · simpa only [cylinder,Set.preimage_univ] using he ∅ Set.univ MeasurableSet.univ

/-- Finite linear combinations of indicators of finite observations
are dense in the path L² space under every finite path law. -/
theorem path_cylinders_span_dense {T : Type*} (X : T → Type*)
    [∀ t, MeasurableSpace (X t)] (μ : Measure (∀ t, X t)) [IsFiniteMeasure μ] :
    let D := path_cylinders_measure_dense X μ
    let C : Set (Lp ℝ 2 μ) :=
      {indicatorConstLp 2 (D.measurable s hs) (measure_ne_top μ s) c |
        (s : Set (∀ t, X t)) (hs : s ∈ measurableCylinders X) (c : ℝ)}
    Dense (Submodule.span ℝ C : Set (Lp ℝ 2 μ)) := by
  let D := path_cylinders_measure_dense X μ
  let C : Set (Lp ℝ 2 μ) :=
    {indicatorConstLp 2 (D.measurable s hs) (measure_ne_top μ s) c |
      (s : Set (∀ t, X t)) (hs : s ∈ measurableCylinders X) (c : ℝ)}
  let S := Submodule.span ℝ C
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  change Dense (S : Set (Lp ℝ 2 μ))
  intro f
  change f ∈ S.topologicalClosure
  refine Lp.induction (by simp) (fun g => g ∈ S.topologicalClosure) ?_ ?_ ?_ f
  · intro c s hs hfin
    have hD := D.indicatorConstLp_subset_closure (p := (2 : ℝ≥0∞)) c
      ⟨s,hs,hfin.ne,rfl⟩
    apply closure_mono _ hD
    rintro g ⟨t,ht,hμt,rfl⟩
    exact Submodule.subset_span ⟨t,ht,c,rfl⟩
  · intro f g hf hg hd hF hG
    exact S.topologicalClosure.add_mem hF hG
  · exact S.isClosed_topologicalClosure


/-- A vector in the cylinder span is represented by a function of a
single finite set of times, obtained by taking unions of the times
used by the summands. -/
theorem path_cylinder_span_finite_read {T : Type*} (X : T → Type*)
    [∀ t, MeasurableSpace (X t)] (μ : Measure (∀ t, X t)) [IsFiniteMeasure μ]
    (f : Lp ℝ 2 μ)
    (hf :
      let D := path_cylinders_measure_dense X μ
      f ∈ Submodule.span ℝ
        {indicatorConstLp 2 (D.measurable s hs) (measure_ne_top μ s) c |
          (s : Set (∀ t, X t)) (hs : s ∈ measurableCylinders X) (c : ℝ)}) :
    ∃ s : Finset T, ∃ g : (∀ t : s, X t) → ℝ,
      Measurable g ∧ ⇑f =ᵐ[μ] g ∘ s.restrict := by
  classical
  let P (f : Lp ℝ 2 μ) := ∃ s : Finset T, ∃ g : (∀ t : s, X t) → ℝ,
    Measurable g ∧ ⇑f =ᵐ[μ] g ∘ s.restrict
  change P f
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨s,hs,c,rfl⟩
    obtain ⟨r,U,hU,rfl⟩ := (mem_measurableCylinders s).1 hs
    refine ⟨r,U.indicator (fun _ => c),measurable_const.indicator hU,?_⟩
    exact indicatorConstLp_coeFn.mono fun x hx => by
      rw [hx]
      rfl
  · exact ⟨∅,fun _ => 0,measurable_const,Lp.coeFn_zero ℝ 2 μ⟩
  · rintro f g _ _ ⟨s,fs,hfs,hs⟩ ⟨t,gt,hgt,ht⟩
    let u := s ∪ t
    let rs : (∀ i : u, X i) → (∀ i : s, X i) := Finset.restrict₂ Finset.subset_union_left
    let rt : (∀ i : u, X i) → (∀ i : t, X i) := Finset.restrict₂ Finset.subset_union_right
    have hrs : Measurable rs := .of_eval fun i => measurable_pi_apply (⟨i,Finset.subset_union_left i.2⟩ : u)
    have hrt : Measurable rt := .of_eval fun i => measurable_pi_apply (⟨i,Finset.subset_union_right i.2⟩ : u)
    refine ⟨u,fun x => fs (rs x)+gt (rt x),(hfs.comp hrs).add (hgt.comp hrt),?_⟩
    filter_upwards [Lp.coeFn_add f g,hs,ht] with x hsum hfx hgx
    rw [hsum,Pi.add_apply,hfx,hgx]
    rfl
  · rintro c g _ ⟨s,gs,hgs,hs⟩
    refine ⟨s,fun x => c*gs x,hgs.const_mul _,?_⟩
    filter_upwards [Lp.coeFn_smul c g,hs] with x hsm hx
    rw [hsm,Pi.smul_apply,hx]
    rfl

/-- A continuous bilinear path estimate on two dense sets extends to
all square-integrable tests. -/
theorem continuous_bilinear_bound_of_dense {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (F : X → Y → ℝ) (hF : Continuous (Function.uncurry F))
    (S : Set X) (T : Set Y) (hS : Dense S) (hT : Dense T) (C : ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ T, |F x y| ≤ C*‖x‖*‖y‖) (x : X) (y : Y) :
    |F x y| ≤ C*‖x‖*‖y‖ := by
  have hdom : IsClosed {z : X × Y | |F z.1 z.2| ≤ C*‖z.1‖*‖z.2‖} :=
    isClosed_le hF.abs ((continuous_const.mul continuous_fst.norm).mul continuous_snd.norm)
  have hh : S ×ˢ T ⊆ {z : X × Y | |F z.1 z.2| ≤ C*‖z.1‖*‖z.2‖} :=
    fun z hz => h z.1 hz.1 z.2 hz.2
  exact closure_minimal hh hdom ((hS.prod hT) (x,y))

/-- If the two starts have the same path marginals, their joint
L² comparison extends from cylinder spans to arbitrary measurable
path tests. The four pullbacks express the two joint experiments. -/
theorem two_start_path_L2_of_cylinders {T U Ω₀ Ω₁ : Type*}
    (X : T → Type*) (Y : U → Type*)
    [∀ t, MeasurableSpace (X t)] [∀ u, MeasurableSpace (Y u)]
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    (μ : Measure (∀ t, X t)) (ν : Measure (∀ u, Y u))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (m₀ : Measure Ω₀) (m₁ : Measure Ω₁)
    (A₀ : Ω₀ → ∀ t, X t) (A₁ : Ω₁ → ∀ t, X t)
    (B₀ : Ω₀ → ∀ u, Y u) (B₁ : Ω₁ → ∀ u, Y u)
    (hA₀ : MeasurePreserving A₀ m₀ μ) (hA₁ : MeasurePreserving A₁ m₁ μ)
    (hB₀ : MeasurePreserving B₀ m₀ ν) (hB₁ : MeasurePreserving B₁ m₁ ν)
    (C : ℝ) :
    let a₀ := Lp.compMeasurePreservingₗᵢ ℝ A₀ hA₀ (p := 2) (E := ℝ)
    let a₁ := Lp.compMeasurePreservingₗᵢ ℝ A₁ hA₁ (p := 2) (E := ℝ)
    let b₀ := Lp.compMeasurePreservingₗᵢ ℝ B₀ hB₀ (p := 2) (E := ℝ)
    let b₁ := Lp.compMeasurePreservingₗᵢ ℝ B₁ hB₁ (p := 2) (E := ℝ)
    let D (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) := inner ℝ (a₁ f) (b₁ g) - inner ℝ (a₀ f) (b₀ g)
    let DX := path_cylinders_measure_dense X μ
    let DY := path_cylinders_measure_dense Y ν
    let S := Submodule.span ℝ
      {indicatorConstLp 2 (DX.measurable s hs) (measure_ne_top μ s) c |
        (s : Set (∀ t, X t)) (hs : s ∈ measurableCylinders X) (c : ℝ)}
    let T' := Submodule.span ℝ
      {indicatorConstLp 2 (DY.measurable s hs) (measure_ne_top ν s) c |
        (s : Set (∀ u, Y u)) (hs : s ∈ measurableCylinders Y) (c : ℝ)}
    (∀ f ∈ S, ∀ g ∈ T', |D f g| ≤ C*‖f‖*‖g‖) →
      ∀ f g, |D f g| ≤ C*‖f‖*‖g‖ := by
  dsimp only
  intro h f g
  refine continuous_bilinear_bound_of_dense _ ?_ _ _ (path_cylinders_span_dense X μ)
    (path_cylinders_span_dense Y ν) C h f g
  exact ((Lp.compMeasurePreservingₗᵢ ℝ A₁ hA₁ (p := 2) (E := ℝ)).continuous.comp continuous_fst).inner
    ((Lp.compMeasurePreservingₗᵢ ℝ B₁ hB₁ (p := 2) (E := ℝ)).continuous.comp continuous_snd) |>.sub
      (((Lp.compMeasurePreservingₗᵢ ℝ A₀ hA₀ (p := 2) (E := ℝ)).continuous.comp continuous_fst).inner
        ((Lp.compMeasurePreservingₗᵢ ℝ B₀ hB₀ (p := 2) (E := ℝ)).continuous.comp continuous_snd))

private theorem real_lp2_inner_pullback {X Y Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    {m : Measure Ω} {μ : Measure X} {ν : Measure Y}
    {A : Ω → X} {B : Ω → Y} (hA : MeasurePreserving A m μ) (hB : MeasurePreserving B m ν)
    (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    inner ℝ (Lp.compMeasurePreservingₗᵢ ℝ A hA f) (Lp.compMeasurePreservingₗᵢ ℝ B hB g) =
      ∫ x, f (A x) * g (B x) ∂m := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f hA,Lp.coeFn_compMeasurePreserving g hB] with x hx hy
  change inner ℝ (Lp.compMeasurePreserving A hA f x) (Lp.compMeasurePreserving B hB g x) = _
  rw [hx,hy]
  exact mul_comm _ _

private theorem real_lp2_norm_pullback {X Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] {m : Measure Ω} {μ : Measure X}
    {A : Ω → X} (hA : MeasurePreserving A m μ) (f : Lp ℝ 2 μ) :
    ‖f‖ = Real.sqrt (∫ x, (f (A x))^2 ∂m) := by
  have h := real_lp2_inner_pullback hA hA f f
  rw [real_inner_self_eq_norm_sq,LinearIsometry.norm_map] at h
  rw [show (∫ x, (f (A x))^2 ∂m) = (∫ x, f (A x)*f (A x) ∂m) by simp only [pow_two],
    ← h,Real.sqrt_sq (norm_nonneg _)]

/-- A bound on finite reads of two actual experiments extends to
all L² tests of the full paths when the corresponding marginals agree. -/
theorem two_start_path_L2_of_finite_reads {T U Ω₀ Ω₁ : Type*}
    (X : T → Type*) (Y : U → Type*)
    [∀ t, MeasurableSpace (X t)] [∀ u, MeasurableSpace (Y u)]
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    (μ : Measure (∀ t, X t)) (ν : Measure (∀ u, Y u))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (m₀ : Measure Ω₀) (m₁ : Measure Ω₁)
    (A₀ : Ω₀ → ∀ t, X t) (A₁ : Ω₁ → ∀ t, X t)
    (B₀ : Ω₀ → ∀ u, Y u) (B₁ : Ω₁ → ∀ u, Y u)
    (hA₀ : MeasurePreserving A₀ m₀ μ) (hA₁ : MeasurePreserving A₁ m₁ μ)
    (hB₀ : MeasurePreserving B₀ m₀ ν) (hB₁ : MeasurePreserving B₁ m₁ ν)
    (C : ℝ)
    (h : ∀ (s : Finset T) (t : Finset U) (f : (∀ i : s, X i) → ℝ) (g : (∀ j : t, Y j) → ℝ),
      Measurable f → Measurable g →
      |(∫ x, f (s.restrict (A₁ x))*g (t.restrict (B₁ x)) ∂m₁) -
        ∫ x, f (s.restrict (A₀ x))*g (t.restrict (B₀ x)) ∂m₀| ≤
          C*Real.sqrt (∫ x, (f (s.restrict (A₀ x)))^2 ∂m₀)*
            Real.sqrt (∫ x, (g (t.restrict (B₀ x)))^2 ∂m₀))
    (f : Lp ℝ 2 μ) (g : Lp ℝ 2 ν) :
    |(∫ x, f (A₁ x)*g (B₁ x) ∂m₁)-(∫ x, f (A₀ x)*g (B₀ x) ∂m₀)| ≤ C*‖f‖*‖g‖ := by
  rw [← real_lp2_inner_pullback hA₁ hB₁ f g,← real_lp2_inner_pullback hA₀ hB₀ f g]
  apply two_start_path_L2_of_cylinders X Y μ ν m₀ m₁ A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ C _ f g
  intro F hF G hG
  dsimp only
  obtain ⟨s,F',hFm,hFe⟩ := path_cylinder_span_finite_read X μ F hF
  obtain ⟨t,G',hGm,hGe⟩ := path_cylinder_span_finite_read Y ν G hG
  have H₀ : (∫ x, F (A₀ x)*G (B₀ x) ∂m₀) =
      ∫ x, F' (s.restrict (A₀ x))*G' (t.restrict (B₀ x)) ∂m₀ := by
    apply integral_congr_ae
    filter_upwards [hA₀.quasiMeasurePreserving.ae hFe,hB₀.quasiMeasurePreserving.ae hGe] with x h₁ h₂
    exact congrArg₂ (· * ·) h₁ h₂
  have H₁ : (∫ x, F (A₁ x)*G (B₁ x) ∂m₁) =
      ∫ x, F' (s.restrict (A₁ x))*G' (t.restrict (B₁ x)) ∂m₁ := by
    apply integral_congr_ae
    filter_upwards [hA₁.quasiMeasurePreserving.ae hFe,hB₁.quasiMeasurePreserving.ae hGe] with x h₁ h₂
    exact congrArg₂ (· * ·) h₁ h₂
  have hFn : (∫ x, (F (A₀ x))^2 ∂m₀) = ∫ x, (F' (s.restrict (A₀ x)))^2 ∂m₀ :=
    integral_congr_ae ((hA₀.quasiMeasurePreserving.ae hFe).mono fun x hx => congrArg (· ^ (2:ℕ)) hx)
  have hGn : (∫ x, (G (B₀ x))^2 ∂m₀) = ∫ x, (G' (t.restrict (B₀ x)))^2 ∂m₀ :=
    integral_congr_ae ((hB₀.quasiMeasurePreserving.ae hGe).mono fun x hx => congrArg (· ^ (2:ℕ)) hx)
  rw [real_lp2_inner_pullback hA₁ hB₁ F G,real_lp2_inner_pullback hA₀ hB₀ F G,
    real_lp2_norm_pullback hA₀ F,real_lp2_norm_pullback hB₀ G,H₀,H₁,hFn,hGn]
  exact h s t F' G' hFm hGm


end
end WindowMerge
