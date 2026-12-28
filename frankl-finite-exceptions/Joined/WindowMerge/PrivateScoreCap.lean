module

public import Mathlib.Probability.Distributions.Bernoulli
public import Joined.WindowMerge.GuardedScoreCap
public import Joined.WindowMerge.MeasuredCapOrder

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
open ProbabilityTheory in
theorem private_score_cap_clamped {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure Ω) (ν : Measure Γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (P : Ω → ℝ → Prop) (W : Ω → ℝ → ℝ) (S : Γ → ℝ)
    (scores : Finset ℝ) (hs : scores.Nonempty) (lo hi m : ℝ) (hlohi : lo ≤ hi)
    (hP : ∀ x, Antitone (P x)) (hW : ∀ x, Antitone (W x))
    (hPm : ∀ z, MeasurableSet {x | P x z}) (hWm : ∀ z, Measurable (fun x => W x z))
    (hS : ∀ x z, W x z ∈ scores) (hpass : ∀ x z, P x z → -m ≤ W x z)
    (hSm : Measurable S) (hSc : ∀ᵐ x ∂ν, S x ∈ Icc lo hi)
    (gain err : ℝ → ℝ) (hd : IntervalIntegrable (fun z => gain z-err z) volume lo hi)
    (hdiff : ∀ z ∈ Icc lo hi, measuredCutoffTail ν S z+(gain z-err z) ≤
      measuredCutoffTail μ (fun x => parentClipCutoff (P x) lo hi) z)
    :
    ∃ θ ≤ m, ∃ p : unitInterval,
      let η := μ.prod (bernoulliMeasure true false p)
      let F (x : Ω × Bool) := scoreTieTest (P x.1) (W x.1) (-θ) x.2
      let J (x : Ω × Bool) := parentClipCutoff (F x) lo hi
      Measurable J ∧ (∀ x, Antitone (F x)) ∧
      (∫ x, J x ∂η) = max lo ((∫ x, S x ∂ν)+(∫ z in lo..hi, gain z-err z)) ∧
      (∀ x z, z ∈ Icc lo hi →
        (z < J x → F x z) ∧ (F x z → z ≤ J x) ∧
        (z < J x → -θ ≤ W x.1 z) ∧ (P x.1 z → -θ < W x.1 z → z ≤ J x)) ∧
      (∀ x y coin z, (P x z → P y z) → W x z ≤ W y z → F (x,coin) z → F (y,coin) z) := by
  let T (x) := parentClipCutoff (P x) lo hi
  have hTm : Measurable T := measurable_parent_clip_cutoff P lo hi hlohi hP hPm
  have hTc : ∀ᵐ x ∂μ, T x ∈ Icc lo hi := ae_of_all _ fun _ => parent_clip_cutoff_mem _ _ _ hlohi
  have hiT : IntervalIntegrable (measuredCutoffTail μ T) volume lo hi :=
    by simpa only [one_mul] using measured_weighted_tail_integrable μ T lo hi _ (intervalIntegrable_const (c := (1:ℝ)))
  have hiS : IntervalIntegrable (measuredCutoffTail ν S) volume lo hi :=
    by simpa only [one_mul] using measured_weighted_tail_integrable ν S lo hi _ (intervalIntegrable_const (c := (1:ℝ)))
  have hupper : (∫ x, S x ∂ν)+(∫ z in lo..hi, gain z-err z) ≤ ∫ x, T x ∂μ := by
    have h := intervalIntegral.integral_mono_on hlohi (hiS.add hd) hiT hdiff
    rw [intervalIntegral.integral_add hiS hd,measured_tail_mean ν S hSm lo hi hlohi hSc,
      measured_tail_mean μ T hTm lo hi hlohi hTc] at h
    linarith only [h]
  have hlow : lo ≤ ∫ x, T x ∂μ := by
    rw [← sub_nonneg,← measured_tail_mean μ T hTm lo hi hlohi hTc]
    exact intervalIntegral.integral_nonneg hlohi (fun _ _ => measureReal_nonneg)
  obtain ⟨θ,hθ,r,hr,he,hg⟩ := guarded_score_cap_mean μ P W scores hs lo hi _ m hlohi hP hW
    hPm hWm hS hpass (le_max_left _ _) (max_le hlow hupper)
  let p : unitInterval := ⟨r,hr⟩
  refine ⟨θ,hθ,p,?_⟩
  intro η F J
  have hf (x : Ω × Bool) : Antitone (F x) :=
    score_tie_test_antitone _ _ _ _ (hP x.1) (hW x.1)
  have hm (z) : MeasurableSet {x | F x z} :=
    ((hPm z).preimage measurable_fst).inter
      ((measurableSet_lt measurable_const ((hWm z).comp measurable_fst)).union
        ((measurableSet_eq_fun ((hWm z).comp measurable_fst) measurable_const).inter
          (measurable_snd (measurableSet_singleton true))))
  have hj : Measurable J := measurable_parent_clip_cutoff F lo hi hlohi hf hm
  refine ⟨hj,hf,?_,?_,?_⟩
  · haveI : IsProbabilityMeasure η := by unfold η; infer_instance
    have hiJ : Integrable J η := (integrable_const (max |lo| |hi|)).mono'
      hj.aestronglyMeasurable (ae_of_all _ fun x => by
        obtain ⟨hl,hu⟩ := parent_clip_cutoff_mem (F x) lo hi hlohi
        rw [Real.norm_eq_abs]
        exact abs_le_max_abs_abs hl hu)
    refine (integral_prod J hiJ).trans (Eq.trans ?_ he)
    apply integral_congr_ae
    filter_upwards with x
    rw [integral_bernoulliMeasure,smul_eq_mul,smul_eq_mul,add_comm]
  · intro x z hz
    refine ⟨?_,?_,hg x.1 x.2 z hz⟩
    · intro h
      obtain ⟨t,_,ht,ht'⟩ := (strict_clip_cutoff_pass _ lo hi z hz).mp h
      exact hf x ht.le ht'
    · intro h
      refine le_csSup ?_ (Or.inr ⟨hz,h⟩)
      refine ⟨hi,?_⟩
      rintro y (hy|hy)
      · exact (mem_singleton_iff.mp hy).le.trans hlohi
      exact hy.1.2
  intro x y coin z hxy hle h
  refine ⟨hxy h.1,?_⟩
  rcases h.2 with h|⟨h,hc⟩
  · exact Or.inl (lt_of_lt_of_le h hle)
  have ht : -θ ≤ W y z := h.symm.trans_le hle
  exact ht.eq_or_lt.elim (fun he => Or.inr ⟨he.symm,hc⟩) Or.inl
open ProbabilityTheory in
theorem private_score_cap {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure Ω) (ν : Measure Γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (P : Ω → ℝ → Prop) (W : Ω → ℝ → ℝ) (S : Γ → ℝ)
    (scores : Finset ℝ) (hs : scores.Nonempty) (lo hi m : ℝ) (hlohi : lo ≤ hi)
    (hP : ∀ x, Antitone (P x)) (hW : ∀ x, Antitone (W x))
    (hPm : ∀ z, MeasurableSet {x | P x z}) (hWm : ∀ z, Measurable (fun x => W x z))
    (hS : ∀ x z, W x z ∈ scores) (hpass : ∀ x z, P x z → -m ≤ W x z)
    (hSm : Measurable S) (hSc : ∀ᵐ x ∂ν, S x ∈ Icc lo hi)
    (gain err : ℝ → ℝ) (hd : IntervalIntegrable (fun z => gain z-err z) volume lo hi)
    (hdiff : ∀ z ∈ Icc lo hi, measuredCutoffTail ν S z+(gain z-err z) ≤
      measuredCutoffTail μ (fun x => parentClipCutoff (P x) lo hi) z)
    (hlo : lo ≤ (∫ x, S x ∂ν)+(∫ z in lo..hi, gain z-err z)) :
    ∃ θ ≤ m, ∃ p : unitInterval,
      let η := μ.prod (bernoulliMeasure true false p)
      let F (x : Ω × Bool) := scoreTieTest (P x.1) (W x.1) (-θ) x.2
      let J (x : Ω × Bool) := parentClipCutoff (F x) lo hi
      Measurable J ∧ (∀ x, Antitone (F x)) ∧
      (∫ x, J x ∂η) = (∫ x, S x ∂ν)+(∫ z in lo..hi, gain z-err z) ∧
      (∀ x z, z ∈ Icc lo hi →
        (z < J x → F x z) ∧ (F x z → z ≤ J x) ∧
        (z < J x → -θ ≤ W x.1 z) ∧ (P x.1 z → -θ < W x.1 z → z ≤ J x)) ∧
      (∀ x y coin z, (P x z → P y z) → W x z ≤ W y z → F (x,coin) z → F (y,coin) z) := by
  simpa only [max_eq_right hlo] using private_score_cap_clamped μ ν P W S scores hs lo hi m
    hlohi hP hW hPm hWm hS hpass hSm hSc gain err hd hdiff
end WindowMerge
