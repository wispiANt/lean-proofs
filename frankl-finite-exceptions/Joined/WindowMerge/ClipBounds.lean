module

public import Joined.WindowMerge.ActualCutoffMeasurable

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section

/-- Measurable everywhere, bounded on the indicated set. -/
def ClipBound {Ω : Type*} [MeasurableSpace Ω] (S : Set Ω) (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, |f x| ≤ C

namespace ClipBound
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {S : Set Ω} {T : Set Γ} {f g : Ω → ℝ}

theorem of_finite {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (S : Set Ω) (F : ι → ℝ) (u : Ω → ι) (hu : Measurable u) :
    ClipBound S (fun x => F (u x)) := by
  exact ⟨(measurable_of_finite F).comp hu,∑ i, |F i|,Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun x _ => Finset.single_le_sum (f := fun i => |F i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (u x))⟩

theorem test (S : Set Ω) (P : Ω → Prop) [DecidablePred P] (hp : MeasurableSet {x | P x}) :
    ClipBound S (fun x => if P x then 1 else 0) := by
  refine ⟨measurable_const.ite hp measurable_const,1,zero_le_one,?_⟩
  intro x _
  dsimp only
  split <;> norm_num

theorem continuous_read (S : Set Ω) (a b : ℝ) (F : ℝ → ℝ) (hF : Continuous F)
    (u : Ω → ℝ) (hu : Measurable u) (h : ∀ x ∈ S, u x ∈ Icc a b) :
    ClipBound S (fun x => F (u x)) := by
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a b) hF.continuousOn
  exact ⟨hF.measurable.comp hu,max M 0,le_max_right _ _,fun x hx => by
    rw [← Real.norm_eq_abs]; exact (hm _ (h x hx)).trans (le_max_left _ _)⟩

theorem sub (hf : ClipBound S f) (hg : ClipBound S g) :
    ClipBound S (fun x => f x-g x) := by
  obtain ⟨hF,C,hC,hf⟩ := hf
  obtain ⟨hG,D,hD,hg⟩ := hg
  exact ⟨hF.sub hG,C+D,add_nonneg hC hD,
    fun x hx => (abs_sub _ _).trans (add_le_add (hf x hx) (hg x hx))⟩

theorem mul (hf : ClipBound S f) (hg : ClipBound S g) :
    ClipBound S (fun x => f x*g x) := by
  obtain ⟨hF,C,hC,hf⟩ := hf
  obtain ⟨hG,D,hD,hg⟩ := hg
  exact ⟨hF.mul hG,C*D,mul_nonneg hC hD,fun x hx => by
    rw [abs_mul]; exact mul_le_mul (hf x hx) (hg x hx) (abs_nonneg _) hC⟩

theorem comp (hf : ClipBound S f) (u : Γ → Ω) (hu : Measurable u) (h : MapsTo u T S) :
    ClipBound T (fun x => f (u x)) := by
  obtain ⟨hF,C,hC,hf⟩ := hf
  exact ⟨hF.comp hu,C,hC,fun x hx => hf _ (h hx)⟩

theorem ite (P : Ω → Prop) [DecidablePred P] (hP : MeasurableSet {x | P x})
    (hf : ClipBound (S ∩ {x | P x}) f) (hg : ClipBound S g) :
    ClipBound S (fun x => if P x then f x else g x) := by
  obtain ⟨hF,C,hC,hf⟩ := hf
  obtain ⟨hG,D,hD,hg⟩ := hg
  refine ⟨hF.ite hP hG,max C D,le_max_of_le_left hC,fun x hx => ?_⟩
  dsimp only
  split
  · next h => exact (hf x ⟨hx,h⟩).trans (le_max_left _ _)
  · exact (hg x hx).trans (le_max_right _ _)

theorem indicator (P : Set Ω) (hP : MeasurableSet P) (hf : ClipBound (S ∩ P) f) :
    ClipBound S (P.indicator f) := by
  classical
  exact ite (fun x => x ∈ P) hP hf ⟨measurable_const,0,le_rfl,fun _ _ => by simp⟩

theorem integrable (hf : ClipBound S f) (μ : Measure Ω) [IsFiniteMeasure μ]
    (h : ∀ᵐ x ∂μ, x ∈ S) : Integrable f μ := by
  obtain ⟨hF,C,_,hf⟩ := hf
  exact Integrable.mono' (integrable_const C) hF.aestronglyMeasurable
    (h.mono fun x hx => by rw [Real.norm_eq_abs]; exact hf x hx)

theorem all_integrable (hf : ClipBound univ f) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable f μ := hf.integrable μ (Filter.Eventually.of_forall fun _ => mem_univ _)

theorem average (S : Set Ω) (T : Set Γ) (ν : Measure Γ) [IsFiniteMeasure ν]
    (hT : ∀ᵐ y ∂ν, y ∈ T) (F : Ω → Γ → ℝ)
    (hf : ClipBound (S ×ˢ T) (fun p => F p.1 p.2)) :
    ClipBound S (fun x => ∫ y, F x y ∂ν) := by
  obtain ⟨hF,C,hC,hf⟩ := hf
  refine ⟨(hF.stronglyMeasurable.integral_prod_right').measurable,
    ∫ _ : Γ, C ∂ν, integral_nonneg fun _ => hC,fun x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (integrable_const C)
    (hT.mono fun y hy => by rw [Real.norm_eq_abs]; exact hf (x,y) ⟨hx,hy⟩)

theorem interval (a b : ℝ) (hab : a ≤ b) {F : ℝ → ℝ} (hf : ClipBound (Icc a b) F) :
    IntervalIntegrable F volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hf.integrable _ ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Ioc_subset_Icc_self hx))

theorem interval_average (S : Set Ω) (a b : ℝ) (hab : a ≤ b) (F : Ω → ℝ → ℝ)
    (hf : ClipBound (S ×ˢ Icc a b) (fun p => F p.1 p.2)) :
    ClipBound S (fun x => ∫ y in a..b, F x y) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact average S _ _ ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Ioc_subset_Icc_self hx) F hf

end ClipBound
end
end WindowMerge
