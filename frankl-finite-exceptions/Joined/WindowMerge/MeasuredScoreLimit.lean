module

public import Joined.WindowMerge.MeasuredTailExcess
public import Joined.WindowMerge.ScoreCapPinning

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace WindowMerge

noncomputable section

private theorem pin_point (j v R p s : ℝ) (hR : 1 ≤ R) (hp : 1 ≤ p) (hs : 0 < s) :
    |j-v| ≤ (j-v)+2*s+4*R*(if s < v-j then 1 else 0)+
      4*((if R < |j| then |j|^p else 0)+(if R < |v| then |v|^p else 0)) := by
  have haux (x : ℝ) : 0 ≤ (if R < |x| then |x|^p else 0) ∧
      |x| ≤ R+(if R < |x| then |x|^p else 0) := by
    split_ifs with hx
    · have h := Real.rpow_le_rpow_of_exponent_le (hR.trans hx.le) hp
      rw [Real.rpow_one] at h
      exact ⟨by positivity,by linarith⟩
    · exact ⟨le_rfl,by linarith⟩
  obtain ⟨hj,hj'⟩ := haux j
  obtain ⟨hv,hv'⟩ := haux v
  rw [abs_le]
  by_cases h : s < v-j
  · rw [ite_eq_left h]
    constructor <;> linarith [le_abs_self v,neg_le_abs j]
  · rw [ite_eq_right h]
    constructor <;> linarith

private theorem tail_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Ω → ℝ) (hX : Measurable X) (R p : ℝ)
    (hi : Integrable (fun x => |X x|^p) μ) :
    Integrable (fun x => if R < |X x| then |X x|^p else 0) μ :=
  hi.indicator (show MeasurableSet {x | R < |X x|} by measurability)

/-- Mean pinning with a one-sided comparison on varying probability
spaces. The same tail condition suffices for both L¹ and Lᵖ. -/
theorem measured_score_cap_power_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (J V : ∀ n, Ω n → ℝ) (hJ : ∀ n, Measurable (J n)) (hV : ∀ n, Measurable (V n))
    (p : ℝ) (hp : 1 ≤ p)
    (hi : ∀ n, Integrable (fun x => J n x-V n x) (μ n))
    (hJp : ∀ n, Integrable (fun x => |J n x|^p) (μ n))
    (hVp : ∀ n, Integrable (fun x => |V n x|^p) (μ n))
    (hmean : Tendsto (fun n => ∫ x, J n x-V n x ∂μ n) atTop (𝓝 0))
    (hone : ∀ s > 0, Tendsto (fun n => (μ n).real {x | s < V n x-J n x}) atTop (𝓝 0))
    (hUI : ∀ ε > 0, ∃ R ≥ (1:ℝ), ∀ᶠ n in atTop,
      (∫ x, if R < |J n x| then |J n x|^p else 0 ∂μ n) +
      (∫ x, if R < |V n x| then |V n x|^p else 0 ∂μ n) ≤ ε) :
    Tendsto (fun n => ∫ x, |J n x-V n x|^p ∂μ n) atTop (𝓝 0) := by
  have hL1 : Tendsto (fun n => ∫ x, |J n x-V n x| ∂μ n) atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
      (integral_nonneg fun _ => abs_nonneg _), ?_⟩
    intro a ha
    let s := a/16
    have hs : 0 < s := by unfold s; positivity
    obtain ⟨R,hR,hTail⟩ := hUI s hs
    have hpos : 0 < 4*R := by linarith
    have hbad := (hone s hs).eventually (gt_mem_nhds (div_pos hs hpos))
    filter_upwards [hmean.eventually (gt_mem_nhds hs),hbad,hTail] with n hm hb ht
    let E := {x | s < V n x-J n x}
    have he : MeasurableSet E := measurableSet_lt measurable_const ((hV n).sub (hJ n))
    let T (x : Ω n) := (if R < |J n x| then |J n x|^p else 0)+
      (if R < |V n x| then |V n x|^p else 0)
    have h₁ := tail_integrable (J n) (hJ n) R p (hJp n)
    have h₂ := tail_integrable (V n) (hV n) R p (hVp n)
    have h₃ : Integrable T (μ n) := h₁.add h₂
    have h₄ := (integrable_const (μ := μ n) (1:ℝ)).indicator he
    have hl : (∫ x, |J n x-V n x| ∂μ n) ≤ ∫ x, (J n x-V n x)+2*s+
        4*R*E.indicator (fun _ => (1:ℝ)) x+4*T x ∂μ n := by
      refine integral_mono (hi n).abs ((((hi n).add (integrable_const _)).add
        (h₄.const_mul _)).add (h₃.const_mul _)) ?_
      intro x
      exact pin_point _ _ _ _ _ hR hp hs
    have hi₁ : Integrable (fun x => J n x-V n x+2*s) (μ n) := (hi n).add (integrable_const _)
    have hi₂ : Integrable (fun x => J n x-V n x+2*s+4*R*E.indicator (fun _ => (1:ℝ)) x) (μ n) :=
      hi₁.add (h₄.const_mul _)
    rw [integral_add hi₂ (h₃.const_mul _),
      integral_add hi₁ (h₄.const_mul _),
      integral_add (hi n) (integrable_const _), integral_const, integral_const_mul,
      integral_indicator he, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, integral_const_mul] at hl
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hl
    have hT : (∫ x, T x ∂μ n) ≤ s := by unfold T; rw [integral_add h₁ h₂]; exact ht
    have hb' : 4*R*((μ n) E).toReal < s := by
      rw [mul_comm]
      exact (lt_div_iff₀ hpos).mp hb
    change (∫ x, J n x-V n x ∂μ n) < s at hm
    linarith only [hm,hb',hT,hl,hs,show 16*s=a by unfold s; ring]
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
    (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _), ?_⟩
  intro a ha
  let c := (2:ℝ)^p
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨R,hR,hTail⟩ := hUI (a/(4*c)) (by positivity)
  have hr := zero_lt_one.trans_le hR
  let d := (2*R)^(p-1)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [hL1.eventually (gt_mem_nhds (by positivity : 0 < a/(4*d))),hTail] with n hl ht
  have h₁ := tail_integrable (J n) (hJ n) R p (hJp n)
  have h₂ := tail_integrable (V n) (hV n) R p (hVp n)
  have hbd : (∫ x, |J n x-V n x|^p ∂μ n) ≤ ∫ x, d*|J n x-V n x|+
      c*((if R < |J n x| then |J n x|^p else 0)+(if R < |V n x| then |V n x|^p else 0)) ∂μ n := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
      (((hi n).abs.const_mul _).add ((h₁.add h₂).const_mul _)) (Eventually.of_forall fun x => ?_)
    simpa only [Finset.univ_unique,Finset.sum_singleton,one_mul] using
      score_cap_power_from_l1 (fun _ : Unit => 1) (fun _ => J n x) (fun _ => V n x)
        (fun _ => zero_le_one) R p hr hp
  have hj : Integrable (fun x => (if R < |J n x| then |J n x|^p else 0)+
      (if R < |V n x| then |V n x|^p else 0)) (μ n) := h₁.add h₂
  rw [integral_add ((hi n).abs.const_mul _) (hj.const_mul _),
    integral_const_mul, integral_const_mul, integral_add h₁ h₂] at hbd
  have hmain := mul_le_mul_of_nonneg_left (le_of_lt hl) hd.le
  have herr := mul_le_mul_of_nonneg_left ht hc.le
  have he (r : ℝ) (hr : 0 < r) : r*(a/(4*r)) = a/4 := by field_simp
  rw [he _ hd] at hmain
  rw [he _ hc] at herr
  exact hbd.trans_lt (by linarith only [hmain,herr,ha])

end
end WindowMerge
