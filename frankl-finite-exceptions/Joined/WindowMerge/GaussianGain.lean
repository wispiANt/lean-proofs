module

public import Joined.WindowMerge.CompactError
public import Joined.WindowMerge.GaussianReadLimit
public import Joined.WindowMerge.MergeUniformTail
public import Joined.WindowMerge.ScaledKernelLimit
public import Joined.WindowMerge.SmoothStepExists

@[expose] public section

open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal Topology
namespace WindowMerge
noncomputable section

private theorem spread_unit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (s : ℝ) : measuredCutoffSpread μ X s ≤ 1 := by
  unfold measuredCutoffSpread
  rw [Real.sqrt_le_iff]
  exact ⟨zero_le_one,by nlinarith [sq_nonneg (measuredCutoffTail μ X s-1/2)]⟩

set_option maxHeartbeats 1500000 in
theorem measured_gaussian_gain {Ω Ω' : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
    (μ : ∀ n, Measure (Ω n)) (ν : ∀ n, Measure (Ω' n))
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (X : ∀ n, Ω n → ℝ) (Y : ∀ n, Ω' n → ℝ)
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (h M C : ℝ) (hh : 2 < h) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n)
    (hx : ∀ n, Integrable (fun x => |X n x|^h) (μ n) ∧ (∫ x, |X n x|^h ∂μ n) ≤ M)
    (hy : ∀ n, Integrable (fun y => |Y n y|^h) (ν n) ∧ (∫ y, |Y n y|^h ∂ν n) ≤ M)
    (D : ℕ → ℝ × ℝ → ℝ) (hD : ∀ n, Measurable (D n))
    (hb : ∀ n z, |D n z| ≤ C*τ n*measuredCutoffSpread (μ n) (X n) z.1*
      measuredCutoffSpread (ν n) (Y n) z.2)
    (L : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hL : ∀ n, |L n| ≤ K*τ n)
    {Γ : ℕ → Type*} [∀ n, MeasurableSpace (Γ n)]
    (ρ : ∀ n, ℝ × ℝ → ProbabilityMeasure (Γ n))
    (W : ∀ n, ℝ × ℝ → Γ n → ℝ × ℝ) (F G : ∀ n, ℝ × ℝ → Γ n → ℝ)
    (hw : ∀ n z, Measurable (W n z))
    (hf : ∀ n z x, F n z x = 0 ∨ F n z x = 1)
    (hg : ∀ n z x, G n z x = 0 ∨ G n z x = 1)
    (ha : ∀ z, Tendsto (fun n => (ρ n z : Measure (Γ n)).real
      {x | F n z x ≠ if 0 ≤ (W n z x).1 then 1 else 0}) atTop (𝓝 0))
    (hb' : ∀ z, Tendsto (fun n => (ρ n z : Measure (Γ n)).real
      {x | G n z x ≠ if 0 ≤ (W n z x).2 then 1 else 0}) atTop (𝓝 0))
    (a b : ℝ≥0) (ha₀ : a ≠ 0) (hb₀ : b ≠ 0)
    (hlim : ∀ z, Tendsto (fun n => (ρ n z).map (W n z)) atTop
      (𝓝 (⟨(gaussianReal (-z.1) a).prod (gaussianReal (-z.2) b),inferInstance⟩ :
        ProbabilityMeasure (ℝ × ℝ))))
    (hτ₀ : Tendsto τ atTop (𝓝 0))
    (U : ℝ) (hU : 0 ≤ U)
    (hker : ∀ (g : ℝ → ℝ) (M' D' : ℝ), Differentiable ℝ g → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      0 ≤ M' → 0 ≤ D' → (∀ x, |deriv g x| ≤ M') →
      (∀ x y, |deriv g x-deriv g y| ≤ D'*|x-y|) →
      ∃ B : ℝ, ∀ z, ∀ᶠ n in atTop,
        |D n z-L n*(∫ x, deriv g (W n z x).1*deriv g (W n z x).2 ∂(ρ n z : Measure (Γ n)))| ≤
        U*τ n*(Real.sqrt (∫ x, (F n z x-g (W n z x).1)^2 ∂(ρ n z : Measure (Γ n)))+
          Real.sqrt (∫ x, (G n z x-g (W n z x).2)^2 ∂(ρ n z : Measure (Γ n))))+B*(τ n)^2) :
    Tendsto (fun n => ((∫ z, D n z ∂(volume.prod volume))-L n)/τ n) atTop (𝓝 0) := by
  apply measured_gain_from_compact_steps μ ν X Y hX hY h M C hh hM hC τ hτ hx hy D hD hb
    (gaussianReal 0 a) (gaussianReal 0 b) L K hK hL
  intro R _ δ hδ
  let m := volume.restrict (Ioc (-R) R)
  let p := m.prod m
  haveI : IsFiniteMeasure m := by unfold m; infer_instance
  haveI : IsFiniteMeasure p := by unfold p; infer_instance
  let η := δ/(2*(p.real univ+1))
  have hη : 0 < η := by have := measureReal_nonneg (μ := p) (s := univ); unfold η; positivity
  let c (u : ℝ≥0) := 2*(Real.sqrt (2*Real.pi*u))⁻¹+2
  obtain ⟨ε,hε,hε₁,hs⟩ := smoothing_width U (c a) (c b) η hη
  obtain ⟨g,J,H,hd,hf',hunit,hzero,hone,hJ,hH,hfJ,hfH,hi,hpos,hsupp,hm⟩ :=
    smooth_merge_step_exists ε hε hε₁
  have ho (x : ℝ) (hu : 1 < |x|) := hsupp x (hε₁.trans hu)
  refine ⟨deriv g,deriv g,hf'.measurable,hi,hpos,ho,hm,hf'.measurable,hi,hpos,ho,hm,?_⟩
  obtain ⟨B,hB⟩ := hker g J H hd hunit hJ hH hfJ hfH
  let A (u : ℝ≥0) (s : ℝ) := ∫ x, deriv g (x-s) ∂gaussianReal 0 u
  let Q (z : ℝ × ℝ) := A a z.1*A b z.2
  have hiA (u) := translated_integral_info (gaussianReal 0 u) (deriv g) hf' J hfJ
  have hQ : Measurable Q := ((hiA a).1.comp measurable_fst).mul ((hiA b).1.comp measurable_snd)
  have hq (z) : |Q z| ≤ J^2 := by
    rw [show Q z = A a z.1*A b z.2 by rfl,abs_mul,sq]
    exact mul_le_mul ((hiA a).2 _) ((hiA b).2 _) (abs_nonneg _) hJ
  have hbd (n z) : |D n z| ≤ C*τ n := by
    have hct := mul_nonneg hC (hτ n).le
    refine (hb n z).trans ((mul_le_of_le_one_right
      (mul_nonneg hct (Real.sqrt_nonneg _)) (spread_unit _ _ _)).trans ?_)
    exact mul_le_of_le_one_right hct (spread_unit _ _ _)
  have he (z : ℝ × ℝ) : ∀ᶠ n in atTop, |D n z-L n*Q z| ≤ η*τ n := by
    let P n := ρ n z
    let V n := W n z
    obtain ⟨h₁,h₂⟩ := score_pair_marginals P V (fun n => hw n z)
      ⟨gaussianReal (-z.1) a,inferInstance⟩ ⟨gaussianReal (-z.2) b,inferInstance⟩ (hlim z)
    have hu := gaussian_smoothing_error P (fun n => Prod.fst ∘ V n) (fun n => F n z)
      (fun n => measurable_fst.comp (hw n z)) (fun n => hf n z) (ha z)
      (-z.1) a ha₀ h₁ ε hε g hunit hzero hone
    have hv := gaussian_smoothing_error P (fun n => Prod.snd ∘ V n) (fun n => G n z)
      (fun n => measurable_snd.comp (hw n z)) (fun n => hg n z) (hb' z)
      (-z.2) b hb₀ h₂ ε hε g hunit hzero hone
    have hp := gaussian_read_product P V (fun n => hw n z) a b z.1 z.2 (hlim z) (deriv g) hf' J hfJ
    exact scaled_kernel_pointwise (fun n => D n z) L τ _ _ _ (c a*ε) (c b*ε) U K B (Q z) η
      hU hτ hτ₀ hL hp hu hv hs (hB z)
  have hh' := compact_kernel_approximation p D Q L τ hD hQ hτ C K (J^2) δ hK hδ hbd hL hq he
  have heq : (∫ z, Q z ∂p) = (∫ s, A a s ∂m)*(∫ t, A b t ∂m) :=
    integral_prod_mul (A a) (A b)
  rw [heq] at hh'
  simp only [p,m,Measure.prod_restrict,A] at hh'
  exact hh'
end
end WindowMerge
