module

public import Joined.WindowHomogeneous.PlainNode

@[expose] public section

/-! Errors of the clip and the weight `1+|z|^p` of a node, in the form used for the two kinds of
nodes with gain. -/

open MeasureTheory WindowMerge Set Filter Topology WindowHomogeneous
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace GainNodes
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- A power of the window is small against any power of `τ`. -/
theorem window_pow_small {τ : ℕ → ℝ} (h₀ : ∀ k, 0 < τ k) (h : Tendsto τ atTop (𝓝 0)) (R c : ℝ)
    (n : ℕ) : Tendsto (fun k => (c*winR R (τ k))^(2*n)*τ k) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun k => (τ k)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall h₀⟩)
  have h₂ := ((Real.isLittleO_pow_log_id_atTop (n := n)).tendsto_div_nhds_zero.comp h₁).const_mul
    ((c*R)^(2*n))
  rw [mul_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards [h.eventually (ge_mem_nhds one_pos)] with k hk
  have h₃ : 0 ≤ Real.log (1/τ k) := Real.log_nonneg (by rw [le_div_iff₀ (h₀ k)]; linarith)
  simp only [Function.comp,winR,id]
  rw [← mul_assoc c,mul_pow (c*R),pow_mul (Real.sqrt _),Real.sq_sqrt h₃,one_div,div_inv_eq_mul]
  ring

variable {N d r : ℕ → ℕ} {a b : ℕ} {v : ∀ k, Fin (N k) → ℝ} {τ H : ℕ → ℝ}

theorem readErr_nonneg (d a b : ℕ) : 0 ≤ readErr d a b := by unfold readErr; positivity

theorem inv_tau_le (h : SeqOK N d r a b v τ H) (k : ℕ) : (τ k)⁻¹ ≤ 2*d k := by
  have ht := (h.node k).tau_pos
  have h₁ := (h.node k).tau_ge
  have h₂ := (h.node k).win.tau_le
  have hd : (0:ℝ) ≤ d k := Nat.cast_nonneg _
  rw [inv_le_iff_one_le_mul₀ ht]
  nlinarith [mul_nonneg hd ht.le]

/-- The Poisson error is small against `τ` with every power of the clip. -/
theorem pow_err (h : SeqOK N d r a b v τ H) (n : ℕ) (c : ℝ) :
    Tendsto (fun k => (c*H k)^(2*n)*readErr (d k) a b/τ k) atTop (𝓝 0) := by
  have ha : (0:ℝ) < a := by exact_mod_cast h.a_pos
  have hb : (0:ℝ) < b := by exact_mod_cast h.b_pos
  have hd : Tendsto (fun i => (d i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.d_top
  have e (m : ℕ) (hm : (0:ℝ) < m) :
      Tendsto (fun i => (d i:ℝ)^((n+1:ℕ):ℝ)*Real.exp (-nodeRate (d i) m/12)) atTop (𝓝 0) := by
    have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n+1:ℕ):ℝ) (1/480*(m:ℝ))
      (by positivity)).comp hd
    refine h₁.congr fun i => ?_
    simp only [Function.comp]
    congr 2
    unfold nodeRate; ring
  have h₂ := (((e (a+b) (by push_cast; positivity)).add (e a ha)).add (e b hb)).const_mul
    (2*(c^2)^n)
  simp only [add_zero,mul_zero,Real.rpow_natCast] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂ ?_ ?_
  · refine Eventually.of_forall fun i => ?_
    have h₄ := (h.node i).tau_pos
    have := readErr_nonneg (d i) a b
    rw [pow_mul]; positivity
  · refine Eventually.of_forall fun i => ?_
    have h₃ : H i^2 ≤ d i := by have := (h.node i).deep; nlinarith [sq_nonneg (H i)]
    have h₇ := readErr_nonneg (d i) a b
    have h₈ := inv_tau_le h i
    have h₉ : (H i^2)^n ≤ (d i:ℝ)^n := pow_le_pow_left₀ (sq_nonneg _) h₃ n
    have hd₀ : (0:ℝ) ≤ d i := Nat.cast_nonneg _
    calc (c*H i)^(2*n)*readErr (d i) a b/τ i = (c^2)^n*(H i^2)^n*(τ i)⁻¹*readErr (d i) a b := by
          rw [pow_mul,mul_pow,mul_pow]; ring
      _ ≤ (c^2)^n*(d i:ℝ)^n*(2*d i)*readErr (d i) a b := by
          have := (h.node i).tau_pos; gcongr
      _ = _ := by unfold readErr lev; ring

/-- The weight for the moments up to the third. -/
theorem weight_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 3) (z : ℝ) : 1+|z|^p ≤ 2*(1+|z|^3) := by
  have h₀ := abs_nonneg z
  have h₂ : (0:ℝ) ≤ |z|^3 := by positivity
  rcases le_total |z| 1 with h | h
  · have := Real.rpow_le_one h₀ h hp; linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hp'
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at this
    linarith

theorem weight_continuous {p : ℝ} (hp : 0 ≤ p) : Continuous fun z : ℝ => 1+|z|^p :=
  continuous_const.add (continuous_abs.rpow_const fun _ => Or.inr hp)

theorem weight_nonneg (p z : ℝ) : 0 ≤ 1+|z|^p := by
  have := Real.rpow_nonneg (abs_nonneg z) p; linarith


def BottomFail (d : ℕ → ℕ) (H τ : ℕ → ℝ) (n : ℕ) {P : ∀ k, Finset (Fin (N k)) → Prop}
    (c : ∀ k, CoinTest (N k) (v k) (P k)) : Prop :=
  ∃ C : ℝ, ∀ᶠ k in atTop, 1-(c k).pass (d k) n (-(n*H k)/2) ≤ C*(τ k)^2

variable {P₁ P₂ : ∀ k, Finset (Fin (N k)) → Prop}

/-- The part of the error of a node that does not depend on `z`. -/
def endErr {N : ℕ} {v : Fin N → ℝ} {P₁ P₂ : Finset (Fin N) → Prop} (c₁ : CoinTest N v P₁)
    (c₂ : CoinTest N v P₂) (d a b : ℕ) (H : ℝ) : ℝ :=
  (1-c₁.pass d a (-(a*H)/2))+(1-c₂.pass d b (-(b*H)/2))+2*readErr d a b

theorem half_sizes {N d a b : ℕ} (g : Geo N d a b) : 5*(a*d) ≤ 3*N ∧ 5*(b*d) ≤ 3*N := by
  have := g.facts; omega

theorem endErr_nonneg {N d a b : ℕ} {v : Fin N → ℝ} {τ H : ℝ} (h : NodeOK N d a b v τ H)
    {P₁ P₂ : Finset (Fin N) → Prop} (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) :
    0 ≤ endErr c₁ c₂ d a b H := by
  have hs := half_sizes h.geo
  have ha : (0:ℝ) ≤ a*H := mul_nonneg (Nat.cast_nonneg _) h.H_pos.le
  have hb : (0:ℝ) ≤ b*H := mul_nonneg (Nat.cast_nonneg _) h.H_pos.le
  have h₁ := c₁.pass_le_one h.win h.geo.a_pos hs.1 (z := -(a*H)/2)
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₂ := c₂.pass_le_one h.win h.geo.b_pos hs.2 (z := -(b*H)/2)
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  have := readErr_nonneg d a b
  unfold endErr; linarith

theorem bottom_of_fail {n : ℕ} {P : ∀ k, Finset (Fin (N k)) → Prop}
    {c : ∀ k, CoinTest (N k) (v k) (P k)} (h₀ : ∀ k, 0 < τ k) (h : Tendsto τ atTop (𝓝 0))
    (f : FailSmall d τ H n c) : BottomFail d H τ n c := by
  obtain ⟨C,hC,hf⟩ := f
  refine ⟨C,?_⟩
  filter_upwards [hf,h.eventually (ge_mem_nhds one_pos)] with k hk h₁
  refine hk.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact pow_le_pow_of_le_one (h₀ k).le h₁ (by norm_num)

theorem endErr_small (h : SeqOK N d r a b v τ H) {R : ℝ} (hH : ∀ k, H k = winR R (τ k))
    (c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k)) (c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k))
    (f₁ : FailSmall d τ H a c₁) (f₂ : FailSmall d τ H b c₂) (n : ℕ) (c : ℝ) :
    Tendsto (fun k => (c*H k)^(2*n)*endErr (c₁ k) (c₂ k) (d k) a b (H k)/τ k) atTop (𝓝 0) := by
  obtain ⟨C₁,h₁⟩ := bottom_of_fail (fun k => (h.node k).tau_pos) h.tau f₁
  obtain ⟨C₂,h₂⟩ := bottom_of_fail (fun k => (h.node k).tau_pos) h.tau f₂
  have e₁ := ((window_pow_small (fun k => (h.node k).tau_pos) h.tau R c n).const_mul (C₁+C₂)).add
    ((pow_err h n c).const_mul 2)
  simp only [mul_zero,add_zero] at e₁
  refine squeeze_zero' (Eventually.of_forall fun k => ?_) ?_ e₁
  · have := (h.node k).tau_pos
    have := endErr_nonneg (h.node k) (c₁ k) (c₂ k)
    rw [pow_mul]; positivity
  · filter_upwards [h₁,h₂] with k k₁ k₂
    have ht := (h.node k).tau_pos
    have hp : 0 ≤ (c*H k)^(2*n) := by rw [pow_mul]; positivity
    rw [← hH k,div_le_iff₀ ht]
    have : (C₁+C₂)*((c*H k)^(2*n)*τ k)*τ k+2*((c*H k)^(2*n)*readErr (d k) a b) =
        (c*H k)^(2*n)*(C₁*(τ k)^2+C₂*(τ k)^2+2*readErr (d k) a b) := by ring
    calc _ ≤ (c*H k)^(2*n)*(C₁*(τ k)^2+C₂*(τ k)^2+2*readErr (d k) a b) :=
          mul_le_mul_of_nonneg_left (by unfold endErr; linarith) hp
      _ = _ := by rw [← this]; field_simp

/-- A function on the clip, zero outside. -/
def onClip (x : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := (Icc (-x) x).indicator f

theorem onClip_of {x z : ℝ} (f : ℝ → ℝ) (h : z ∈ Icc (-x) x) : onClip x f z = f z :=
  indicator_of_mem h f

theorem onClip_nonneg {x : ℝ} {f : ℝ → ℝ} (h : ∀ z ∈ Icc (-x) x, 0 ≤ f z) (z : ℝ) :
    0 ≤ onClip x f z := indicator_nonneg h z

theorem onClip_measurable {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) : Measurable (onClip x f) :=
  hf.measurable.indicator measurableSet_Icc

theorem onClip_weight (x : ℝ) (f g : ℝ → ℝ) : (fun z => g z*onClip x f z) =
    (Icc (-x) x).indicator fun z => g z*f z := by
  funext z; unfold onClip
  by_cases h : z ∈ Icc (-x) x
  · rw [indicator_of_mem h,indicator_of_mem h]
  · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]

theorem onClip_integrable {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    Integrable fun z => g z*onClip x f z := by
  rw [onClip_weight,integrable_indicator_iff measurableSet_Icc]
  exact (hg.mul hf).continuousOn.integrableOn_compact isCompact_Icc

theorem onClip_integral {f : ℝ → ℝ} (g : ℝ → ℝ) (x : ℝ) :
    ∫ z, g z*onClip x f z = ∫ z in Icc (-x) x, g z*f z := by
  rw [onClip_weight,integral_indicator measurableSet_Icc]

/-- The weighted integral of a constant on the clip. -/
theorem onClip_const {p x e : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 3) (hx : 1 ≤ x) (he : 0 ≤ e) :
    ∫ z in Icc (-x) x, (1+|z|^p)*e ≤ 8*(x^4*e) := by
  have h₁ (z) (hz : z ∈ Icc (-x) x) : (1+|z|^p)*e ≤ 4*x^3*e := by
    refine mul_le_mul_of_nonneg_right ((weight_le hp hp' z).trans ?_) he
    have h₂ : |z|^3 ≤ x^3 := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hz) 3
    have h₃ : 1 ≤ x^3 := one_le_pow₀ hx
    linarith
  have h₂ : volume.real (Icc (-x) x) = 2*x := by
    rw [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]; ring
  calc _ ≤ ∫ _z in Icc (-x) x, 4*x^3*e := setIntegral_mono_on
        (((weight_continuous hp).mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
        (continuous_const.integrableOn_Icc) measurableSet_Icc h₁
    _ = 8*(x^4*e) := by rw [setIntegral_const,h₂,smul_eq_mul]; ring

end
end GainNodes
