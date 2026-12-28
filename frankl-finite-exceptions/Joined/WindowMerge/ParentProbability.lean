module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Joined.WindowMerge.CompactError
public import Joined.WindowMerge.ProbabilityMesh

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
namespace WindowMerge
open Filter Topology in
theorem parent_score_failure_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (V : ∀ n, Ω n → ℝ) (P S : ∀ n, Ω n → ℝ → Prop)
    (hP : ∀ n x, Antitone (P n x)) (e : ℕ → ℝ → ℝ)
    (he : ∀ n, Measurable (e n)) (hi : ∀ n, Integrable (e n))
    (he₀ : ∀ n t, 0 ≤ e n t) (hl : Tendsto (fun n => ∫ t, e n t) atTop (𝓝 0))
    (hs : ∀ t, Tendsto (fun n => (μ n).real
      {x | t ≤ V n x ∧ ¬ S n x t}) atTop (𝓝 0))
    (hc : ∀ t, ∀ᶠ n in atTop, (μ n).real {x | S n x t ∧ ¬ P n x t} ≤ e n t)
    (z δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => (μ n).real {x | z+δ ≤ V n x ∧ ¬ P n x z}) atTop (𝓝 0) := by
  let A := fun n => {x | z+δ ≤ V n x ∧ ¬ P n x z}
  let p := fun n => (μ n).real (A n)
  let m := volume.restrict (Ioc z (z+δ))
  haveI : IsFiniteMeasure m := by unfold m; infer_instance
  let G (n : ℕ) (t : ℝ) := max (p n-e n t) 0
  have hg n : Measurable (G n) := (measurable_const.sub (he n)).max measurable_const
  have hb n t : ‖G n t‖ ≤ 1 := by
    have hp : p n ≤ 1 := by simpa [p] using measureReal_mono (μ := μ n) (subset_univ (A n))
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (he₀ n t) |>.trans hp) zero_le_one
  have ht : ∀ᵐ t ∂m, Tendsto (fun n => G n t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := z) (b := z+δ))] with t h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (hs t) (Eventually.of_forall fun _ => le_max_right _ _) ?_
    filter_upwards [hc t] with n hn
    have hsub : A n ⊆ {x | t ≤ V n x ∧ ¬ S n x t} ∪ {x | S n x t ∧ ¬ P n x t} := by
      intro x hx
      by_cases hS : S n x t
      · exact Or.inr ⟨hS,fun hp => hx.2 (hP n x h.1.le hp)⟩
      exact Or.inl ⟨h.2.trans hx.1,hS⟩
    exact max_le (sub_le_iff_le_add.mpr ((measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl hn)))) measureReal_nonneg
  have hlim := tendsto_integral_of_dominated_convergence (μ := m) (fun _ => (1:ℝ))
    (fun n => (hg n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hb n)) ht
  simp only [integral_zero] at hlim
  have hh : Tendsto (fun n => ((∫ t, G n t ∂m)+(∫ t, e n t))/δ) atTop (𝓝 0) := by
    simpa using (hlim.add hl).div_const δ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => measureReal_nonneg) ?_
  intro n
  have hj : Integrable (G n) m := (integrable_const (1:ℝ)).mono' (hg n).aestronglyMeasurable
    (Eventually.of_forall (hb n))
  have hu := integral_mono (μ := m) (integrable_const (p n)) (hj.add (hi n).restrict)
    (fun t => show p n ≤ G n t+e n t from sub_le_iff_le_add.mp (le_max_left _ _))
  simp only [Pi.add_apply,integral_add hj (hi n).restrict,integral_const,smul_eq_mul] at hu
  have hm : m.real univ = δ := by
    simp [m,measureReal_def,Real.volume_Ioc,hδ.le]
  rw [hm,mul_comm] at hu
  exact (le_div_iff₀ hδ).mpr (hu.trans (add_le_add le_rfl
    (setIntegral_le_integral (hi n) (Eventually.of_forall (he₀ n)))))
end WindowMerge
