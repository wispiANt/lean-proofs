module

public import Joined.WindowMerge.MeasuredTailExcess

@[expose] public section

open MeasureTheory Set
open Filter Topology
namespace WindowMerge
theorem measured_random_start_tail_power {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (Y : Ω → ℝ → ℝ)
    (hmono : ∀ᵐ x ∂μ, Monotone (fun s => s+Y x s))
    (hX : Measurable X) (hY : Measurable (fun x => Y x 0))
    (hS : Measurable (fun x => X x+Y x (X x)))
    (hfixed : ∀ s z : ℝ, μ.real {x | z ≤ |Y x s|} = μ.real {x | z ≤ |Y x 0|})
    (R U p : ℝ) (hR : 0 ≤ R) (hRU : R ≤ U) (hp : 1 ≤ p)
    (hx : ∀ᵐ x ∂μ, |X x| ≤ U) (hy : ∀ᵐ x ∂μ, ∀ s, |Y x s| ≤ U) :
    (∫ x, if 2*R < |X x+Y x (X x)| then |X x+Y x (X x)|^p else 0 ∂μ) ≤
      2^p*(2*((∫ x, if R/2 < |X x| then |X x|^p else 0 ∂μ)+
        2*(∫ x, if R/2 < |Y x 0| then |Y x 0|^p else 0 ∂μ))) := by
  let V (x) := |Y x 0|
  let S (x) := |X x+Y x (X x)|/2
  let A (x) := |X x|
  have hV : Measurable V := continuous_abs.measurable.comp hY
  have hA : Measurable A := continuous_abs.measurable.comp hX
  have hs : Measurable S := (continuous_abs.measurable.comp hS).div_const _
  have hsu : ∀ᵐ x ∂μ, S x ≤ U := by
    filter_upwards [hx,hy] with x hx' hy'
    unfold S
    linarith [abs_add_le (X x) (Y x (X x)),hy' (X x)]
  have hcomp (z : ℝ) : measuredCutoffTail μ S z ≤
      measuredCutoffTail μ A z+2*measuredCutoffTail μ V z := by
    let E (s : ℝ) := {x | z ≤ |Y x s|}
    have hsub : {x | z ≤ S x} ≤ᵐ[μ] {x | z ≤ A x} ∪ (E z ∪ E (-z)) := by
      filter_upwards [hmono] with x hm
      intro h
      by_contra he
      simp only [E,A,mem_union,mem_ofPred,not_or,not_le] at he
      obtain ⟨hl,hu⟩ := abs_lt.mp he.1
      have h₁ := (abs_lt.mp he.2.1).2
      have h₂ := (abs_lt.mp he.2.2).1
      have h₃ := hm hl.le
      have h₄ := hm hu.le
      change z ≤ |X x+Y x (X x)|/2 at h
      have h₅ : |X x+Y x (X x)| < 2*z := abs_lt.mpr ⟨by linarith,by linarith⟩
      linarith
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
    refine (measureReal_union_le _ _).trans ?_
    unfold E measuredCutoffTail V
    rw [hfixed z,hfixed (-z),two_mul]
  have hi := cutoff_weighted_tail_integrable μ V (R/2) U p hp
  have hi' : IntervalIntegrable (fun z => p*z^(p-1)*(2*measuredCutoffTail μ V z)) volume (R/2) U := by
    simp_rw [mul_left_comm (p*_) 2]
    exact hi.const_mul _
  have h := measured_tail_power_transfer μ μ S A hs hA R U p hR hRU hp hsu hx
    (fun z => 2*measuredCutoffTail μ V z) hi' (fun z _ => hcomp z)
  have hv : ∀ᵐ x ∂μ, V x ≤ U := hy.mono fun _ h => h 0
  have hc : 0 ≤ R/2 := by positivity
  have hcU : R/2 ≤ U := by linarith
  have he := clipped_power_excess_integrable μ V hV (R/2) U p hc hcU hp hv
  have ht := clipped_tail_power_integrable μ V hV U p hp (R/2) hc hcU hv
  have hb := integral_mono he ht fun x => by
    change (max (V x) (R/2))^p-(R/2)^p ≤ if R/2 < V x then (V x)^p else 0
    split_ifs with hv'
    · rw [max_eq_left hv'.le]
      exact sub_le_self _ (Real.rpow_nonneg hc _)
    rw [max_eq_right (le_of_not_gt hv'),sub_self]
  have heq : (fun z => p*z^(p-1)*(2*measuredCutoffTail μ V z)) =
      fun z => 2*(p*z^(p-1)*measuredCutoffTail μ V z) := by funext z; ring
  rw [heq,intervalIntegral.integral_const_mul,
    ← measured_upper_tail_power_excess μ V hV (R/2) U p hc hcU (by linarith) hv] at h
  have hf (x) : (if 2*R < |X x+Y x (X x)| then |X x+Y x (X x)|^p else 0) =
      2^p*(if R < S x then (S x)^p else 0) := by
    have hiff : 2*R < |X x+Y x (X x)| ↔ R < S x := by unfold S; constructor <;> intro <;> linarith
    simp only [hiff]
    split
    · rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by unfold S; positivity),
        show 2*S x = |X x+Y x (X x)| by unfold S; ring]
    simp
  simp_rw [hf]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num))) (by norm_num))) (by positivity)
open Filter Topology in
theorem split_uniform_integrability {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → ℝ) (Y : ∀ n, Ω n → ℝ → ℝ)
    (p : ℝ) (hp : 1 ≤ p)
    (hmono : ∀ n, ∀ᵐ x ∂μ n, Monotone (fun s => s+Y n x s))
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (fun x => Y n x 0))
    (hS : ∀ n, Measurable (fun x => X n x+Y n x (X n x)))
    (hfixed : ∀ n s z, (μ n).real {x | z ≤ |Y n x s|} = (μ n).real {x | z ≤ |Y n x 0|})
    (hb : ∀ n, ∃ U : ℝ, ∀ᵐ x ∂μ n, |X n x| ≤ U ∧ ∀ s, |Y n x s| ≤ U)
    (hx : ∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x, if R < |X n x| then |X n x|^p else 0 ∂μ n) ≤ ε)
    (hy : ∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x, if R < |Y n x 0| then |Y n x 0|^p else 0 ∂μ n) ≤ ε) :
    ∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x, if R < |X n x+Y n x (X n x)| then |X n x+Y n x (X n x)|^p else 0 ∂μ n) ≤ ε := by
  intro ε hε
  let δ := ε/(6*(2:ℝ)^p)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : Tendsto (fun R : ℝ => R/2/2) atTop atTop :=
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)).atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop (0:ℝ),ht.eventually (hx δ hδ),ht.eventually (hy δ hδ)]
    with R hR h₁ h₂
  filter_upwards [h₁,h₂] with n hn hm
  obtain ⟨U,hU⟩ := hb n
  have h := measured_random_start_tail_power (μ n) (X n) (Y n) (hmono n) (hX n) (hY n)
    (hS n) (hfixed n) (R/2) (max (R/2) U) p (by positivity) (le_max_left _ _) hp
    (hU.mono fun _ hx => hx.1.trans (le_max_right _ _))
    (hU.mono fun _ hx s => (hx.2 s).trans (le_max_right _ _))
  rw [show 2*(R/2) = R by ring] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hn (mul_le_mul_of_nonneg_left hm (by norm_num))) (by norm_num))
    (by positivity)).trans_eq ?_)
  unfold δ
  field_simp
  <;> ring
end WindowMerge
