module

public import Joined.WindowMerge.ContinuousScoreCapMean

@[expose] public section

open MeasureTheory Set
namespace WindowMerge

theorem guarded_score_cap_mean {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Ω → ℝ → Prop) (W : Ω → ℝ → ℝ)
    (scores : Finset ℝ) (hs : scores.Nonempty) (lo hi μ m : ℝ) (hlohi : lo ≤ hi)
    (hP : ∀ x, Antitone (P x)) (hW : ∀ x, Antitone (W x))
    (hPm : ∀ z, MeasurableSet {x | P x z}) (hWm : ∀ z, Measurable (fun x => W x z))
    (hS : ∀ x z, W x z ∈ scores) (hpass : ∀ x z, P x z → -m ≤ W x z)
    (hlo : lo ≤ μ) (hhi : μ ≤ ∫ x, parentClipCutoff (P x) lo hi ∂ν) :
    ∃ θ ≤ m, ∃ p : ℝ, p ∈ Icc 0 1 ∧
      (∫ x, (1-p)*parentClipCutoff (scoreTieTest (P x) (W x) (-θ) false) lo hi +
        p*parentClipCutoff (scoreTieTest (P x) (W x) (-θ) true) lo hi ∂ν) = μ ∧
      ∀ x coin s, s ∈ Icc lo hi →
        let J := parentClipCutoff (scoreTieTest (P x) (W x) (-θ) coin) lo hi
        (s < J → -θ ≤ W x s) ∧ (P x s → -θ < W x s → s ≤ J) := by
  classical
  let f (z : ℝ) := max (-m) z
  let V (x : Ω) (t : ℝ) := f (W x t)
  have hv (x) : Antitone (V x) := fun _ _ h => max_le_max le_rfl (hW x h)
  have hm (t) : Measurable (fun x => V x t) := measurable_const.max (hWm t)
  obtain ⟨u,hu,p,hp,he⟩ := continuous_score_cap_mean ν P V (scores.image f) (hs.image _)
    lo hi μ hlohi hP hv hPm hm (fun x z => Finset.mem_image_of_mem f (hS x z)) hlo hhi
  have hθ : -u ≤ m := by
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hu
    exact neg_le.mp (le_max_left _ _)
  have heq (x coin) : scoreTieTest (P x) (V x) u coin = scoreTieTest (P x) (W x) u coin := by
    funext z
    by_cases h : P x z
    · simp only [scoreTieTest,V,f,max_eq_right (hpass x z h)]
    · simp [scoreTieTest,h]
  refine ⟨-u,hθ,p,hp,?_,?_⟩
  · simp only [heq] at he
    simpa only [neg_neg] using he
  intro x coin s hs'
  rw [neg_neg]
  constructor
  · intro h
    obtain ⟨z,_,hz,hz'⟩ := (strict_clip_cutoff_pass _ lo hi s hs').mp h
    exact (show u ≤ W x z from hz'.2.elim le_of_lt (fun h => h.1.ge)).trans (hW x hz.le)
  · intro h hp'
    refine le_csSup ?_ (Or.inr ⟨hs',h,Or.inl hp'⟩)
    refine ⟨hi,?_⟩
    rintro y (hy|hy)
    · exact (mem_singleton_iff.mp hy).le.trans hlohi
    exact hy.1.2
end WindowMerge
