module

public import Joined.WindowHomogeneous.FixedMerge
public import Joined.WindowMerge.GainCorrection

@[expose] public section

/-! The step of the induction 18.7 at constant sizes: two states merge to a state of a parent test,
with the mean of 15.2 and the gains and errors of the node. -/

open MeasureTheory WindowMerge Set Filter Topology ProbabilityTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {N d r : ℕ → ℕ} {a b : ℕ} {v : ∀ k, Fin (N k) → ℝ} {τ H : ℕ → ℝ}
variable {P₁ P₂ P : ∀ k, Finset (Fin (N k)) → Prop}

theorem abs_mean_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → ℝ} (hT : Measurable T) {x q M : ℝ} (hc : ∀ ω, T ω ∈ Icc (-x) x)
    (hq : 1 ≤ q) (h : ∫ ω, |T ω|^q ∂μ ≤ M) : |∫ ω, T ω ∂μ| ≤ 1+M := by
  have hI : Integrable (fun ω => |T ω|^q) μ := by
    refine Integrable.of_bound ((continuous_abs.measurable.comp hT).pow_const q).aestronglyMeasurable
      (x^q) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr (hc ω)) (by linarith)
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |T ω| ∂μ ≤ ∫ ω, (1+|T ω|^q) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
          ((integrable_const _).add hI) (ae_of_all _ fun ω => by
            rcases le_total |T ω| 1 with k | k
            · exact k.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
            · have := Real.rpow_le_rpow_of_exponent_le k hq
              rw [Real.rpow_one] at this
              dsimp only; linarith)
    _ = 1+∫ ω, |T ω|^q ∂μ := by rw [integral_add (integrable_const _) hI]; simp
    _ ≤ _ := by linarith

/-- Bounded moments of the cutoffs of the merge, for all indices. -/
theorem state_moments (h : SeqOK N d r a b v τ H) (c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k))
    (c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k)) {q : ℝ} (hq : 1 < q)
    (s₁ : ∃ M : ℝ, ∀ᶠ k in atTop, (c₁ k).moment (d k) a (H k) q ≤ M)
    (s₂ : ∃ M : ℝ, ∀ᶠ k in atTop, (c₂ k).moment (d k) b (H k) q ≤ M) (s : ℕ → ℝ)
    (hs : ∀ k, s k ∈ Icc (-(a*H k)) (a*H k)) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ k, ∫ x, |cutA (h.node k).geo (H k) (c₁ k) (c₂ k) x|^q
        ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k) ≤ M) ∧
      ∀ k, ∫ x, |cutB (h.node k).geo (H k) (c₁ k) (c₂ k) (s k) x|^q
        ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k) ≤ M := by
  obtain ⟨M₁,k₁⟩ := s₁
  obtain ⟨M₂,k₂⟩ := s₂
  have e₁ := (h.clip_err a (h := q) (by linarith)).eventually (ge_mem_nhds zero_lt_one)
  have e₂ := (h.clip_err b (h := q) (by linarith)).eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨M₃,k₃,k₄⟩ := bounded_all (M := M₁+1) (f := fun k =>
    ∫ x, |cutA (h.node k).geo (H k) (c₁ k) (c₂ k) x|^q
      ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k)) (by
    filter_upwards [k₁,e₁] with k k₅ k₆
    have := (abs_le.mp (cut_moments (h.node k) hq (c₁ k) (c₂ k)).1).2
    linarith)
  obtain ⟨M₄,k₅,k₆⟩ := bounded_all (M := M₂+1) (f := fun k =>
    ∫ x, |cutB (h.node k).geo (H k) (c₁ k) (c₂ k) (s k) x|^q
      ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k)) (by
    filter_upwards [k₂,e₂] with k k₅ k₆
    have := (abs_le.mp ((cut_moments (h.node k) hq (c₁ k) (c₂ k)).2 (s k) (hs k))).2
    linarith)
  exact ⟨max M₃ M₄,k₃.trans (le_max_left _ _),fun k => (k₄ k).trans (le_max_left _ _),
    fun k => (k₆ k).trans (le_max_right _ _)⟩

/-- The mean of the split, from the means of the children. -/
theorem split_mean (h : SeqOK N d r a b v τ H) (c₁ : ∀ k, CoinTest (N k) (v k) (P₁ k))
    (c₂ : ∀ k, CoinTest (N k) (v k) (P₂ k)) {q : ℝ} (hq : 2 < q)
    (s₁ : FixedState N d v H a q P₁ c₁) (s₂ : FixedState N d v H b q P₂ c₂) :
    Tendsto (fun k => ((∫ x, cutS (h.node k).geo (H k) (c₁ k) (c₂ k) x
        ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k))-(c₁ k).mean (d k) a (a*H k)-
      (c₂ k).mean (d k) b (b*H k)-(scoreM (r k) (v k)-scoreJ (r k) (v k))/2)/τ k) atTop (𝓝 0) := by
  have hA (k) : 0 ≤ (a:ℝ)*H k := mul_nonneg (Nat.cast_nonneg _) (h.node k).H_pos.le
  have hB (k) : 0 ≤ (b:ℝ)*H k := mul_nonneg (Nat.cast_nonneg _) (h.node k).H_pos.le
  obtain ⟨M,m₀,m₁,m₂⟩ := state_moments h c₁ c₂ (by linarith) s₁.moment s₂.moment
    (fun k => -(a*H k)) (fun k => ⟨le_rfl,by linarith [hA k]⟩)
  have k₁ := fixed_gain h c₁ c₂ s₁.miss s₂.miss hq m₀ m₁ m₂
  have k₂ := (h.tau_err a).add (h.tau_err b)
  rw [add_zero] at k₂
  have k₃ : Tendsto (fun k => (((∫ x, cutA (h.node k).geo (H k) (c₁ k) (c₂ k) x
        ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k))-(c₁ k).mean (d k) a (a*H k))+
      ((∫ x, cutB (h.node k).geo (H k) (c₁ k) (c₂ k) (-(a*H k)) x
        ∂pairLaw (h.node k).geo (H k) (c₁ k) (c₂ k))-(c₂ k).mean (d k) b (b*H k)))/τ k)
        atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) k₂
    haveI := pairLaw_prob (h.node k) (c₁ k) (c₂ k)
    have ht := (h.node k).tau_pos
    have m := cut_measurable (h.node k) (c₁ k) (c₂ k)
    have t := cut_tails (h.node k) (c₁ k) (c₂ k)
    have j₁ := mean_compare _ m.1 (hA k) (cutA_mem (h.node k) (c₁ k) (c₂ k))
      ((c₁ k).pass_continuous (d k) a) t.1
    have j₂ := mean_compare _ (m.2 (-(a*H k))) (hB k) (cutB_mem (h.node k) (c₁ k) (c₂ k) _)
      ((c₂ k).pass_continuous (d k) b) (t.2 _ ⟨le_rfl,by linarith [hA k]⟩)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ht,← add_div]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add j₁ j₂)) ht.le
  have k₄ := k₁.add k₃
  rw [add_zero] at k₄
  refine k₄.congr fun k => ?_
  rw [← add_div]
  congr 1
  unfold cutS
  ring

end
end WindowHomogeneous
