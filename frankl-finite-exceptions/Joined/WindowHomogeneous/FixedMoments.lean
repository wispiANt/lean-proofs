module

public import Joined.WindowHomogeneous.AbsMoment
public import Joined.WindowHomogeneous.FixedGain

@[expose] public section

/-! Bounded moments of the children give bounded moments of the two cutoffs of a merge, at every
start, and uniform integrability at smaller exponents. -/

open MeasureTheory WindowMerge Set Filter Topology
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- `E|T|^h` of a test on its clip. -/
def CoinTest.moment {N : ℕ} {v : Fin N → ℝ} {P : Finset (Fin N) → Prop} (c : CoinTest N v P)
    (d n : ℕ) (H h : ℝ) : ℝ := ∫ z in (0:ℝ)..(n*H), h*z^(h-1)*c.wide d n z

theorem cut_moments {N d a b : ℕ} {v : Fin N → ℝ} {τ H h : ℝ} {P₁ P₂ : Finset (Fin N) → Prop}
    (k : NodeOK N d a b v τ H) (hh : 1 < h) (c₁ : CoinTest N v P₁) (c₂ : CoinTest N v P₂) :
    |(∫ x, |cutA k.geo H c₁ c₂ x|^h ∂pairLaw k.geo H c₁ c₂)-c₁.moment d a H h| ≤
        (a*H)^h*(2*readErr d a b) ∧
      ∀ s ∈ Icc (-(a*H)) (a*H), |(∫ x, |cutB k.geo H c₁ c₂ s x|^h ∂pairLaw k.geo H c₁ c₂)-
        c₂.moment d b H h| ≤ (b*H)^h*(2*readErr d a b) := by
  haveI := pairLaw_prob k c₁ c₂
  have ha : (0:ℝ) ≤ a*H := mul_nonneg (Nat.cast_nonneg _) k.H_pos.le
  have hb : (0:ℝ) ≤ b*H := mul_nonneg (Nat.cast_nonneg _) k.H_pos.le
  have m := cut_measurable k c₁ c₂
  have t := cut_tails k c₁ c₂
  exact ⟨abs_moment_compare _ m.1 ha hh (ae_of_all _ fun x =>
      parent_clip_cutoff_mem _ _ _ (by linarith)) (c₁.pass_continuous d a) t.1,
    fun s hs => abs_moment_compare _ (m.2 s) hb hh (ae_of_all _ fun x =>
      parent_clip_cutoff_mem _ _ _ (by linarith)) (c₂.pass_continuous d b) (t.2 s hs)⟩

/-- Powers of the clip do not matter against the Poisson error. -/
theorem SeqOK.clip_err {N d r : ℕ → ℕ} {a b : ℕ} {v : ∀ k, Fin (N k) → ℝ} {τ H : ℕ → ℝ}
    (k : SeqOK N d r a b v τ H) (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun i => (n*H i)^h*(2*readErr (d i) a b)) atTop (𝓝 0) := by
  have ha : (0:ℝ) < a := by exact_mod_cast k.a_pos
  have hb : (0:ℝ) < b := by exact_mod_cast k.b_pos
  have hd : Tendsto (fun i => (d i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp k.d_top
  have e (m : ℕ) (hm : (0:ℝ) < m) :
      Tendsto (fun i => (d i:ℝ)^h*Real.exp (-nodeRate (d i) m/12)) atTop (𝓝 0) := by
    have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero h (1/480*(m:ℝ))
      (by positivity)).comp hd
    refine h₁.congr fun i => ?_
    simp only [Function.comp]
    congr 2
    unfold nodeRate; ring
  have h₂ := (((e (a+b) (by push_cast; positivity)).add (e a ha)).add (e b hb)).const_mul
    (2*(n:ℝ)^h)
  simp only [add_zero,mul_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂ ?_ ?_
  · refine Eventually.of_forall fun i => ?_
    have := (k.node i).H_pos
    unfold readErr; positivity
  · refine Eventually.of_forall fun i => ?_
    have h₀ := (k.node i).H_pos
    have h₃ : H i ≤ d i := by
      have h₄ := (k.node i).deep
      have h₅ : (1:ℝ) ≤ d i := by exact_mod_cast (k.node i).win.d_pos
      nlinarith [sq_nonneg (H i-1)]
    have h₆ : (n*H i)^h ≤ (n:ℝ)^h*(d i:ℝ)^h := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)) hh
    have h₇ : 0 ≤ readErr (d i) a b := by unfold readErr; positivity
    calc _ ≤ (n:ℝ)^h*(d i:ℝ)^h*(2*readErr (d i) a b) :=
          mul_le_mul_of_nonneg_right h₆ (by linarith)
      _ = _ := by unfold readErr lev; ring

theorem truncated_power {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → ℝ} (hT : Measurable T) {x D p h M : ℝ} (hc : ∀ ω, |T ω| ≤ x) (hD : 0 < D)
    (hp : 0 ≤ p) (hh : p ≤ h) (hM : ∫ ω, |T ω|^h ∂μ ≤ M) :
    ∫ ω, (if D < |T ω| then |T ω|^p else 0) ∂μ ≤ D^(p-h)*M := by
  have hint (q : ℝ) (hq : 0 ≤ q) : Integrable (fun ω => |T ω|^q) μ := by
    refine Integrable.of_bound ((continuous_abs.measurable.comp hT).pow_const q).aestronglyMeasurable (x^q)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hc ω) hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg hD.le _))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) ((hint h (hp.trans hh)).const_mul _)
    (ae_of_all _ fun ω => ?_)
  · dsimp only; split_ifs
    · exact Real.rpow_nonneg (abs_nonneg _) _
    · exact le_rfl
  · dsimp only; split_ifs with hω
    · have h₁ : 0 < |T ω| := hD.trans hω
      calc |T ω|^p = |T ω|^(p-h)*|T ω|^h := by rw [← Real.rpow_add h₁]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hD hω.le (by linarith)) (Real.rpow_nonneg h₁.le _)
    · positivity

theorem truncated_small {p h M ε : ℝ} (hph : p < h) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, 0 < D ∧ D^(p-h)*M ≤ ε := by
  have h₁ : Tendsto (fun D : ℝ => D^(p-h)*M) atTop (𝓝 (0*M)) := by
    refine Tendsto.mul_const M ?_
    have := tendsto_rpow_neg_atTop (sub_pos.mpr hph)
    simpa using this
  rw [zero_mul] at h₁
  exact (eventually_gt_atTop 0).and (h₁.eventually (ge_mem_nhds hε))

end
end WindowHomogeneous
