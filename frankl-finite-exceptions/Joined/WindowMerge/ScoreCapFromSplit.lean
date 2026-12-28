module

public import Joined.WindowMerge.MeasuredScoreLimit
public import Joined.WindowMerge.ParentProbability
public import Joined.WindowMerge.ScoreCapTailPower
public import Joined.WindowMerge.SplitScoreAgreement
public import Joined.WindowMerge.ThresholdPinning

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace WindowMerge

set_option maxHeartbeats 800000 in
theorem score_cap_power_from_split {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (V J S : ∀ n, Ω n → ℝ) (θ U : ℕ → ℝ) (W : ∀ n, Ω n → ℝ → ℝ)
    (P : ∀ n, Ω n → ℝ → Prop) (e err : ℕ → ℝ → ℝ) (p m : ℝ) (hp : 1 ≤ p)
    (hV : ∀ n, Measurable (V n)) (hJ : ∀ n, Measurable (J n)) (hS : ∀ n, Measurable (S n))
    (hu : Tendsto U atTop atTop) (hθ : ∀ n, θ n ≤ m)
    (hJu : ∀ n, ∀ᵐ x ∂μ n, |J n x| ≤ U n) (hSu : ∀ n, ∀ᵐ x ∂μ n, |S n x| ≤ U n)
    (hP : ∀ n x, Antitone (P n x))
    (he : ∀ n, Measurable (e n)) (hi : ∀ n, Integrable (e n))
    (he₀ : ∀ n t, 0 ≤ e n t) (hl : Tendsto (fun n => ∫ t, e n t) atTop (𝓝 0))
    (hs : ∀ t, Tendsto (fun n => (μ n).real
      {x | t ≤ V n x ∧ S n x < t}) atTop (𝓝 0))
    (hc : ∀ n t, |t| ≤ U n → (μ n).real {x | t ≤ S n x ∧ ¬ P n x t} ≤ e n t)
    (ht : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, (μ n).real {x | R < |V n x|} ≤ ε)
    (hw : ∀ s, ∀ δ > 0, Tendsto (fun n => (μ n).real
      {x | δ < |W n x s-(V n x-s)|}) atTop (𝓝 0))
    (hcut : ∀ n s, |s| ≤ U n → ∀ x,
      (s < J n x → -θ n ≤ W n x s) ∧ (P n x s → -θ n < W n x s → s ≤ J n x))
    (hε : ∀ n t, 0 ≤ t → t ≤ U n → (μ n).real {x | -m ≤ W n x t} +
      (e n (-t)+(μ n).real {x | W n x (-t) ≤ 1}) ≤ err n t)
    (hI : ∀ n, Integrable (fun x => J n x-V n x) (μ n))
    (hJp : ∀ n, Integrable (fun x => |J n x|^p) (μ n))
    (hVp : ∀ n, Integrable (fun x => |V n x|^p) (μ n))
    (hm : Tendsto (fun n => ∫ x, J n x-V n x ∂μ n) atTop (𝓝 0))
    (K : ℝ) (hk : ∀ᶠ n in atTop, Integrable (fun x => (max (J n x-V n x) 0)^2) (μ n) ∧
      (∫ x, (max (J n x-V n x) 0)^2 ∂μ n) ≤ K)
    (hUI : ∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ᶠ n in atTop,
      (∫ x, if R/2 < |S n x| then |S n x|^p else 0 ∂μ n) ≤ ε ∧
      (∫ x, if R < |V n x| then |V n x|^p else 0 ∂μ n) ≤ ε ∧
      IntervalIntegrable (fun z => p*z^(p-1)*err n z) volume (R/2) (U n) ∧
      (∫ z in R/2..U n, p*z^(p-1)*err n z) ≤ ε) :
    (∀ δ > 0, ∀ᶠ n in atTop, -δ ≤ θ n) ∧
    Tendsto (fun n => ∫ x, |J n x-V n x|^p ∂μ n) atTop (𝓝 0) := by
  have hparent := parent_score_failure_limit μ V P (fun n x t => t ≤ S n x) hP e he hi he₀ hl
    (fun t => by simpa only [not_le] using hs t)
    (fun t => (hu.eventually (eventually_ge_atTop |t|)).mono fun n h => hc n t h)
  obtain ⟨hpin,hone⟩ := score_threshold_pinning μ V J θ W P ht hw hparent
    (fun s => (hu.eventually (eventually_ge_atTop |s|)).mono fun n h => hcut n s h) hI hm K hk
  refine ⟨hpin,measured_score_cap_power_limit μ J V hJ hV p hp hI hJp hVp hm hone ?_⟩
  intro ε hε₀
  obtain ⟨R,hR,hRu⟩ := ((eventually_ge_atTop (1:ℝ)).and (hUI (ε/5) (by positivity))).exists
  have hR₀ := zero_le_one.trans hR
  refine ⟨R,hR,?_⟩
  filter_upwards [hRu,hpin 1 zero_lt_one,hu.eventually (eventually_ge_atTop R)]
    with n hn hθ₁ hRU
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hn
  have ha (t) (hz : t ∈ Icc (R/2) (U n)) : |t| ≤ U n := by
    rw [abs_of_nonneg (show 0 ≤ t by linarith [hz.1])]
    exact hz.2
  have hb (t) (hz : t ∈ Icc (R/2) (U n)) : |-t| ≤ U n := by rw [abs_neg]; exact ha t hz
  have ht' := score_cap_absolute_tail_power (μ n) (J n) (S n) (hJ n) (hS n) R (U n) p
    hR₀ hRU hp (hJu n) (hSu n) (W n) (P n) m (err n) h₃
    (fun t hz x hx => (neg_le_neg (hθ n)).trans ((hcut n t (ha t hz) x).1 hx))
    (fun t hz x hx hw' => (hcut n (-t) (hb t hz) x).2 hx (by linarith))
    (fun t hz => (add_le_add le_rfl (add_le_add (hc n (-t) (hb t hz)) le_rfl)).trans
      (hε n t (by linarith [hz.1]) hz.2))
  linarith only [ht',h₁,h₂,h₄]
end WindowMerge
