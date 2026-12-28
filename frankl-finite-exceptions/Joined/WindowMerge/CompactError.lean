module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
namespace WindowMerge

theorem compact_error_envelope {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (F : ℕ → Z → ℝ) (hf : ∀ n, Measurable (F n)) (C δ : ℝ)
    (hb : ∀ n z, |F n z| ≤ C) (hδ : 0 < δ)
    (he : ∀ z, ∀ᶠ n in atTop, |F n z| ≤ δ/(2*(μ.real univ+1))) :
    ∀ᶠ n in atTop, |∫ z, F n z ∂μ| ≤ δ := by
  let η := δ/(2*(μ.real univ+1))
  have hp : 0 ≤ μ.real univ := measureReal_nonneg
  have hη : 0 < η := by unfold η; positivity
  let G (n : ℕ) (z : Z) := max (|F n z|-η) 0
  have hg (n) : Measurable (G n) := ((continuous_abs.measurable.comp (hf n)).sub_const η).max measurable_const
  have hb' (n z) : ‖G n z‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hb n z]) ((abs_nonneg _).trans (hb n z))
  have hl (z) : Tendsto (fun n => G n z) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he z] with n hn
    exact (max_eq_right (sub_nonpos.mpr hn)).symm
  have hi := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => C)
    (fun n => (hg n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (hb' n)) (Eventually.of_forall hl)
  simp only [integral_zero] at hi
  filter_upwards [hi.eventually (gt_mem_nhds (half_pos hδ))] with n hn
  have hj : Integrable (G n) μ := (integrable_const C).mono' (hg n).aestronglyMeasurable
    (Eventually.of_forall (hb' n))
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (hj.add (integrable_const η))
    (Eventually.of_forall fun z => show |F n z| ≤ G n z+η from
      sub_le_iff_le_add.mp (le_max_left _ _))).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add hj (integrable_const η),integral_const,smul_eq_mul]
  have hh : 2*(μ.real univ+1)*η = δ := by
    rw [mul_comm]; exact div_mul_cancel₀ _ (by positivity)
  change (∫ z, G n z ∂μ) < δ/2 at hn
  nlinarith

theorem compact_kernel_approximation {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsFiniteMeasure μ] (D : ℕ → Z → ℝ) (Q : Z → ℝ) (L τ : ℕ → ℝ)
    (hD : ∀ n, Measurable (D n)) (hQ : Measurable Q) (hτ : ∀ n, 0 < τ n)
    (C K B δ : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hd : ∀ n z, |D n z| ≤ C*τ n) (hl : ∀ n, |L n| ≤ K*τ n) (hq : ∀ z, |Q z| ≤ B)
    (he : ∀ z, ∀ᶠ n in atTop, |D n z-L n*Q z| ≤ δ/(2*(μ.real univ+1))*τ n) :
    ∀ᶠ n in atTop, |(∫ z, D n z ∂μ)-L n*(∫ z, Q z ∂μ)| ≤ δ*τ n := by
  let F (n : ℕ) (z : Z) := (D n z-L n*Q z)/τ n
  have hf (n) : Measurable (F n) := ((hD n).sub (hQ.const_mul _)).div_const _
  have hb (n z) : |F n z| ≤ C+K*B := by
    unfold F; rw [abs_div,abs_of_pos (hτ n),div_le_iff₀ (hτ n)]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,add_mul,mul_right_comm K]
    exact add_le_add (hd n z) (mul_le_mul (hl n) (hq z) (abs_nonneg _) (mul_nonneg hK (hτ n).le))
  have hh (z) : ∀ᶠ n in atTop, |F n z| ≤ δ/(2*(μ.real univ+1)) := by
    filter_upwards [he z] with n hn
    unfold F; rwa [abs_div,abs_of_pos (hτ n),div_le_iff₀ (hτ n)]
  filter_upwards [compact_error_envelope μ F hf _ _ hb hδ hh] with n hn
  have hi : Integrable (D n) μ := (integrable_const (C*τ n)).mono' (hD n).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hd n z)
  have hj : Integrable Q μ := (integrable_const B).mono' hQ.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hq z)
  unfold F at hn
  rwa [integral_div,integral_sub hi (hj.const_mul _),integral_const_mul,abs_div,
    abs_of_pos (hτ n),div_le_iff₀ (hτ n)] at hn
end WindowMerge
