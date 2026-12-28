module

public import Joined.WindowHomogeneous.FixedNode

@[expose] public section

/-! One merge at constant size, from states to a state. -/

open MeasureTheory WindowMerge Set Filter Topology ProbabilityTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

theorem bounded_all {f : ℕ → ℝ} {M : ℝ} (h : ∀ᶠ k in atTop, f k ≤ M) :
    ∃ M' : ℝ, 0 ≤ M' ∧ ∀ k, f k ≤ M' := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  refine ⟨max (max M 0) (∑ k ∈ Finset.range n, |f k|),
    (le_max_right _ _).trans (le_max_left _ _),fun k => ?_⟩
  by_cases hk : n ≤ k
  · exact (hn k hk).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |f k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (not_le.mp hk)))).trans (le_max_right _ _)

theorem mean_compare {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → ℝ} (hT : Measurable T) {x δ : ℝ} (hx : 0 ≤ x) (hc : ∀ ω, T ω ∈ Icc (-x) x)
    {p : ℝ → ℝ} (hp : Continuous p) (hd : ∀ z ∈ Ioc (-x) x, |measuredCutoffTail μ T z-p z| ≤ δ) :
    |(∫ ω, T ω ∂μ)-(-x+∫ z in (-x)..x, p z)| ≤ 2*x*δ := by
  have i₁ : IntervalIntegrable (fun z => measuredCutoffTail μ T z) volume (-x) x := by
    simpa using mul_tail_integrable μ T (continuous_const (y := (1:ℝ))) measurable_id (-x) x
  rw [mean_layer μ hT hx hc (p := measuredCutoffTail μ T) (fun _ _ => rfl),
    add_sub_add_left_eq_sub,← intervalIntegral.integral_sub i₁ (hp.intervalIntegrable _ _)]
  refine (Real.norm_eq_abs _).symm.le.trans ?_
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -x) (b := x)
    (f := fun z => measuredCutoffTail μ T z-p z) (C := δ) (fun z hz => by
      rw [uIoc_of_le (by linarith)] at hz
      exact hd z hz)
  refine this.trans (le_of_eq ?_)
  rw [show x- -x = 2*x by ring,abs_of_nonneg (by linarith)]; ring

/-- The largest score is not too small. -/
theorem NodeOK.tau_ge {N d a b : ℕ} {v : Fin N → ℝ} {τ H : ℝ} (h : NodeOK N d a b v τ H) :
    1 ≤ 2*d*τ^2 := by
  have h₁ := h.win.norm
  have hN : (2:ℝ) ≤ N := by exact_mod_cast h.win.two_le
  have hd : (0:ℝ) < d := by exact_mod_cast h.win.d_pos
  have h₂ : ∑ x, (v x)^2 ≤ N*τ^2 := by
    refine (Finset.sum_le_sum fun x _ => (sq_le_sq' (abs_le.mp (h.win.bound x)).1
      (abs_le.mp (h.win.bound x)).2)).trans ?_
    simp
  have h₃ : (N:ℝ)-1 ≤ N*(d*τ^2) := by
    rw [← h₁]; calc _ ≤ d*(N*τ^2) := mul_le_mul_of_nonneg_left h₂ hd.le
      _ = _ := by ring
  by_contra h₄
  push Not at h₄
  nlinarith

/-- The Poisson error is small against `τ`. -/
theorem SeqOK.tau_err {N d r : ℕ → ℕ} {a b : ℕ} {v : ∀ k, Fin (N k) → ℝ} {τ H : ℕ → ℝ}
    (k : SeqOK N d r a b v τ H) (n : ℕ) :
    Tendsto (fun i => 2*(n*H i)*readErr (d i) a b/τ i) atTop (𝓝 0) := by
  have h₁ := (k.clip_err n (h := 3) (by norm_num)).const_mul (2:ℝ)
  have ha : (0:ℝ) < a := by exact_mod_cast k.a_pos
  have hb : (0:ℝ) < b := by exact_mod_cast k.b_pos
  have hd : Tendsto (fun i => (d i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp k.d_top
  have e (m : ℕ) (hm : (0:ℝ) < m) :
      Tendsto (fun i => (d i:ℝ)^(2:ℝ)*Real.exp (-nodeRate (d i) m/12)) atTop (𝓝 0) := by
    have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/480*(m:ℝ))
      (by positivity)).comp hd
    refine h₁.congr fun i => ?_
    simp only [Function.comp]
    congr 2
    unfold nodeRate; ring
  have h₂ := (((e (a+b) (by push_cast; positivity)).add (e a ha)).add (e b hb)).const_mul
    (4*(n:ℝ))
  simp only [add_zero,mul_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂ ?_ ?_
  · refine Eventually.of_forall fun i => ?_
    have h₃ := (k.node i).H_pos
    have h₄ := (k.node i).tau_pos
    unfold readErr; positivity
  · refine Eventually.of_forall fun i => ?_
    have h₀ := (k.node i).H_pos
    have ht := (k.node i).tau_pos
    have hτ := (k.node i).tau_ge
    have hd₁ : (1:ℝ) ≤ d i := by exact_mod_cast (k.node i).win.d_pos
    have h₄ := (k.node i).deep
    have h₇ : 0 ≤ readErr (d i) a b := by unfold readErr; positivity
    have h₈ : H i/τ i ≤ 2*(d i:ℝ)^(2:ℝ) := by
      rw [div_le_iff₀ ht,Real.rpow_two]
      have h₅ : H i ≤ d i*(d i*τ i)*2 := by
        refine (sq_le_sq₀ h₀.le (by positivity)).mp ?_
        have : (d i:ℝ) ≤ (d i*(d i*τ i)*2)^2 := by
          have h₆ : (d i*(d i*τ i)*2)^2 = 2*(d i:ℝ)^3*(2*d i*τ i^2) := by ring
          rw [h₆]
          nlinarith [pow_le_pow_right₀ hd₁ (show 1 ≤ 3 by norm_num),pow_pos (by linarith : (0:ℝ) < d i) 3]
        nlinarith [sq_nonneg (H i)]
      linarith [h₅]
    calc 2*(n*H i)*readErr (d i) a b/τ i = 2*n*(H i/τ i)*readErr (d i) a b := by ring
      _ ≤ 2*n*(2*(d i:ℝ)^(2:ℝ))*readErr (d i) a b := by gcongr
      _ = _ := by unfold readErr lev; ring

end
end WindowHomogeneous
