module

public import Joined.WindowMerge.AgreementMean
public import Joined.WindowMerge.CapPositiveSecond
public import Joined.WindowMerge.GuardedScoreCap
public import Joined.WindowMerge.ScoreCapFromSplit

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace WindowMerge

set_option maxHeartbeats 900000 in
theorem score_cap_power_from_agreement {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (V J S : ∀ n, Ω n → ℝ) (θ U : ℕ → ℝ) (W : ∀ n, Ω n → ℝ → ℝ)
    (P : ∀ n, Ω n → ℝ → Prop) (e err : ℕ → ℝ → ℝ) (p m : ℝ) (hp : 2 ≤ p)
    (hV : ∀ n, Measurable (V n)) (hJ : ∀ n, Measurable (J n)) (hS : ∀ n, Measurable (S n))
    (hu : Tendsto U atTop atTop) (hθ : ∀ n, θ n ≤ m)
    (hJu : ∀ n, ∀ᵐ x ∂μ n, |J n x| ≤ U n) (hSu : ∀ n, ∀ᵐ x ∂μ n, |S n x| ≤ U n)
    (hP : ∀ n x, Antitone (P n x))
    (he : ∀ n, Measurable (e n)) (hi : ∀ n, Integrable (e n))
    (he₀ : ∀ n t, 0 ≤ e n t) (hl : Tendsto (fun n => ∫ t, e n t) atTop (𝓝 0))
    (hs : ∀ t, Tendsto (fun n => (μ n).real
      {x | ¬ (t ≤ V n x ↔ t ≤ S n x)}) atTop (𝓝 0))
    (hc : ∀ n t, |t| ≤ U n → (μ n).real {x | t ≤ S n x ∧ ¬ P n x t} ≤ e n t)
    (hw : ∀ s, ∀ δ > 0, Tendsto (fun n => (μ n).real
      {x | δ < |W n x s-(V n x-s)|}) atTop (𝓝 0))
    (hcut : ∀ n s, |s| ≤ U n → ∀ x,
      (s < J n x → -θ n ≤ W n x s) ∧ (P n x s → -θ n < W n x s → s ≤ J n x))
    (hε : ∀ n t, 0 ≤ t → t ≤ U n → (μ n).real {x | -m ≤ W n x t} +
      (e n (-t)+(μ n).real {x | W n x (-t) ≤ 1}) ≤ err n t)
    (hSp : ∀ n, Integrable (fun x => |S n x|^p) (μ n))
    (hJp : ∀ n, Integrable (fun x => |J n x|^p) (μ n))
    (hVp : ∀ n, Integrable (fun x => |V n x|^p) (μ n))
    (hm : Tendsto (fun n => (∫ x, J n x ∂μ n)-(∫ x, S n x ∂μ n)) atTop (𝓝 0))
    (hUI : ∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x, if R/2 < |S n x| then |S n x|^p else 0 ∂μ n) ≤ ε ∧
      (∫ x, if R < |V n x| then |V n x|^p else 0 ∂μ n) ≤ ε ∧
      IntervalIntegrable (fun z => p*z^(p-1)*err n z) volume (R/2) (U n) ∧
      (∫ z in R/2..U n, p*z^(p-1)*err n z) ≤ ε) :
    (∀ δ > 0, ∀ᶠ n in atTop, -δ ≤ θ n) ∧
    Tendsto (fun n => ∫ x, |J n x-V n x|^p ∂μ n) atTop (𝓝 0) := by
  have hp' : 1 ≤ p := by linarith
  have ht := power_tail_tight μ V hV p hp' hVp (fun ε h =>
    (hUI ε h).mono fun _ hu => hu.mono fun _ hn => hn.2.1)
  have hmean := agreement_mean_limit μ V S hV hS p hp' hVp hSp hs
    (fun ε h => (hUI ε h).mono fun _ hu => hu.mono fun _ hn => ⟨hn.1,hn.2.1⟩)
  have hj n := first_integrable_of_power (μ n) _ (hJ n) p hp' (hJp n)
  have hv n := first_integrable_of_power (μ n) _ (hV n) p hp' (hVp n)
  have hlim : Tendsto (fun n => ∫ x, J n x-V n x ∂μ n) atTop (𝓝 0) := by
    simpa only [integral_sub (hj _) (hv _),sub_add_sub_cancel,add_zero] using hm.add hmean
  obtain ⟨R,hR,hRu⟩ := ((eventually_ge_atTop (1:ℝ)).and (hUI 1 zero_lt_one)).exists
  refine score_cap_power_from_split μ V J S θ U W P e err p m hp' hV hJ hS hu hθ hJu hSu hP
    he hi he₀ hl ?_ hc ht hw hcut hε (fun n => (hj n).sub (hv n)) hJp hVp hlim
    (4*R^2+6) ?_ hUI
  · intro t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs t)
      (fun _ => measureReal_nonneg)
      (fun n => measureReal_mono fun x hx heq => not_lt_of_ge (heq.mp hx.1) hx.2)
  filter_upwards [hRu,hu.eventually (eventually_ge_atTop R)] with n hn hRU
  have htail (t) (hz : t ∈ Icc (R/2) (U n)) : (μ n).real {x | t < J n x} ≤ err n t := by
    have h₀ : 0 ≤ t := by linarith [hz.1]
    have hsub : {x | t < J n x} ⊆ {x | -m ≤ W n x t} := fun x hx =>
      (neg_le_neg (hθ n)).trans ((hcut n t (by rw [abs_of_nonneg h₀]; exact hz.2) x).1 hx)
    exact (measureReal_mono hsub).trans ((le_add_of_nonneg_right
      (add_nonneg (he₀ n (-t)) measureReal_nonneg)).trans (hε n t h₀ hz.2))
  obtain ⟨hint,hb⟩ := score_cap_positive_second (μ n) (J n) (V n) (hJ n) (hV n)
    R (U n) p hR hRU hp (hJu n) (hVp n) (err n) hn.2.2.1 htail
  exact ⟨hint,by linarith only [hb,hn.2.1,hn.2.2.2]⟩
end WindowMerge
