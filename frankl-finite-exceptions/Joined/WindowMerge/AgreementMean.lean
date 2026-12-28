module

public import Joined.WindowMerge.MeasuredScoreLimit
public import Joined.WindowMerge.ProbabilityMesh

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
namespace WindowMerge
theorem agreement_in_probability {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (V S : ∀ n, Ω n → ℝ)
    (ht : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, (μ n).real {x | R < |V n x|} ≤ ε)
    (hs : ∀ t, Tendsto (fun n => (μ n).real
      {x | ¬ (t ≤ V n x ↔ t ≤ S n x)}) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => (μ n).real {x | δ < |S n x-V n x|}) atTop (𝓝 0) := by
  apply probability_mesh_zero μ V _ ht
  intro ε hε
  let D (s : ℝ) n := {x | ¬ (s ≤ V n x ↔ s ≤ S n x)}
  refine ⟨δ/2,fun _ => ∅,fun t n => D (t-δ/2) n ∪ D (t+δ/2) n,half_pos hδ,
    Eventually.of_forall (fun _ => by simpa using hε.le),
    fun t => probability_union_zero μ _ _ (hs _) (hs _),?_⟩
  intro t
  exact Eventually.of_forall fun n x hx h => by
    right
    obtain ⟨hl,hr⟩ := abs_lt.mp h
    rcases lt_abs.mp (show δ < |S n x-V n x| from hx) with hu|hu
    · exact Or.inr fun he => by linarith [he.mpr (by linarith)]
    · exact Or.inl fun he => by linarith [he.mp (by linarith)]

theorem power_tail_tight {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (V : ∀ n, Ω n → ℝ) (hV : ∀ n, Measurable (V n)) (p : ℝ) (hp : 1 ≤ p)
    (hi : ∀ n, Integrable (fun x => |V n x|^p) (μ n))
    (hu : ∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x, if R < |V n x| then |V n x|^p else 0 ∂μ n) ≤ ε) :
    ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, (μ n).real {x | R < |V n x|} ≤ ε := by
  intro ε he
  obtain ⟨R,hR,h⟩ := ((eventually_ge_atTop (1:ℝ)).and (hu _ he)).exists
  refine ⟨R,?_⟩
  filter_upwards [h] with n hn
  have hm : MeasurableSet {x | R < |V n x|} := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hV n))
  rw [← integral_indicator_one hm]
  refine (integral_mono ((integrable_const (1:ℝ)).indicator hm) ((hi n).indicator hm) ?_).trans hn
  intro x
  by_cases hx : R < |V n x|
  · simp only [indicator_of_mem (show x ∈ {x | R < |V n x|} from hx)]
    exact Real.one_le_rpow (hR.trans hx.le) (zero_le_one.trans hp)
  simp only [indicator_of_notMem (show x ∉ {x | R < |V n x|} from hx),le_rfl]

theorem first_integrable_of_power {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (V : Ω → ℝ) (hV : Measurable V)
    (p : ℝ) (hp : 1 ≤ p) (hi : Integrable (fun x => |V x|^p) μ) : Integrable V μ := by
  apply ((integrable_const (1:ℝ)).add hi).mono' hV.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  change ‖V x‖ ≤ 1+|V x|^p
  rw [Real.norm_eq_abs]
  rcases le_total |V x| 1 with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have ha := Real.rpow_le_rpow_of_exponent_le h hp
  rw [Real.rpow_one] at ha
  exact ha.trans (le_add_of_nonneg_left zero_le_one)

theorem agreement_mean_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (V S : ∀ n, Ω n → ℝ) (hV : ∀ n, Measurable (V n)) (hS : ∀ n, Measurable (S n))
    (p : ℝ) (hp : 1 ≤ p) (hVp : ∀ n, Integrable (fun x => |V n x|^p) (μ n))
    (hSp : ∀ n, Integrable (fun x => |S n x|^p) (μ n))
    (hs : ∀ t, Tendsto (fun n => (μ n).real
      {x | ¬ (t ≤ V n x ↔ t ≤ S n x)}) atTop (𝓝 0))
    (hu : ∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x, if R/2 < |S n x| then |S n x|^p else 0 ∂μ n) ≤ ε ∧
      (∫ x, if R < |V n x| then |V n x|^p else 0 ∂μ n) ≤ ε) :
    Tendsto (fun n => (∫ x, S n x ∂μ n)-(∫ x, V n x ∂μ n)) atTop (𝓝 0) := by
  have ht := power_tail_tight μ V hV p hp hVp (fun ε he =>
    (hu ε he).mono fun _ h => h.mono fun _ h' => h'.2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε/8
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨R,hR,hr⟩ := ((eventually_ge_atTop (2:ℝ)).and (hu d hd)).exists
  have hR₀ : 0 < R := by linarith
  filter_upwards [hr,(agreement_in_probability μ V S ht hs d hd).eventually
    (gt_mem_nhds (show 0 < d/(2*R) by positivity))] with n hn hm
  let A := fun x => if R/2 < |S n x| then |S n x|^p else 0
  let B := fun x => if R < |V n x| then |V n x|^p else 0
  let E := {x | d < |S n x-V n x|}
  let I := E.indicator (1 : Ω n → ℝ)
  have ha : Integrable A (μ n) := (hSp n).indicator (show MeasurableSet {x | R/2 < |S n x|} by measurability)
  have hb : Integrable B (μ n) := (hVp n).indicator (show MeasurableSet {x | R < |V n x|} by measurability)
  have he : MeasurableSet E := by unfold E; measurability
  have hi : Integrable I (μ n) := (integrable_const (1:ℝ)).indicator he
  have hpt (x) : |S n x-V n x| ≤ d+2*R*I x+A x+B x := by
    have haux (y t : ℝ) (ht : 1 ≤ t) (hu : t ≤ R) :
        0 ≤ (if t < |y| then |y|^p else 0) ∧ |y| ≤ R+(if t < |y| then |y|^p else 0) := by
      split_ifs with hy
      · have h := Real.rpow_le_rpow_of_exponent_le (ht.trans hy.le) hp
        rw [Real.rpow_one] at h
        exact ⟨by positivity,by linarith⟩
      exact ⟨le_rfl,by linarith⟩
    obtain ⟨ha₀,ha₁⟩ := haux (S n x) (R/2) (by linarith) (by linarith)
    obtain ⟨hb₀,hb₁⟩ := haux (V n x) R (by linarith) le_rfl
    unfold A B I
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx,Pi.one_apply]; linarith [abs_sub (S n x) (V n x)]
    rw [indicator_of_notMem hx]
    change ¬ d < |S n x-V n x| at hx
    linarith
  have h₁ := first_integrable_of_power (μ n) _ (hS n) p hp (hSp n)
  have h₂ := first_integrable_of_power (μ n) _ (hV n) p hp (hVp n)
  rw [Real.dist_eq,sub_zero,← integral_sub h₁ h₂]
  refine abs_integral_le_integral_abs.trans_lt ?_
  have h₃ := ((integrable_const (μ := μ n) d).add (hi.const_mul (2*R)))
  have h₄ := integral_mono (h₁.sub h₂).abs ((h₃.add ha).add hb) hpt
  simp only [Pi.add_apply,Pi.sub_apply] at h₄
  erw [integral_add (h₃.add ha) hb,integral_add h₃ ha,
    integral_add (integrable_const _) (hi.const_mul _)] at h₄
  simp only [integral_const,probReal_univ,one_smul,integral_const_mul,I,integral_indicator_one he] at h₄
  have hh : (μ n).real E*(2*R) < d := (lt_div_iff₀ (by positivity : 0 < 2*R)).mp hm
  change (∫ x, A x ∂μ n) ≤ d ∧ (∫ x, B x ∂μ n) ≤ d at hn
  linarith only [h₄,hh,hn.1,hn.2,show 4*d < ε by unfold d; linarith]
end WindowMerge
