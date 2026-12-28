module

public import Joined.WindowMerge.MeasurableClipCutoff
public import Joined.WindowMerge.MeasuredScoreCap

@[expose] public section

open MeasureTheory Set

namespace WindowMerge

noncomputable section

/-- A finite score set permits an exact real score threshold and
one private tie coin even when the cutoff law is continuous. -/
theorem continuous_score_cap_mean {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Ω → ℝ → Prop) (W : Ω → ℝ → ℝ)
    (scores : Finset ℝ) (hs : scores.Nonempty) (lo hi μ : ℝ) (hlohi : lo ≤ hi)
    (hP : ∀ x, Antitone (P x)) (hW : ∀ x, Antitone (W x))
    (hPm : ∀ z, MeasurableSet {x | P x z}) (hWm : ∀ z, Measurable (fun x => W x z))
    (hS : ∀ x z, W x z ∈ scores)
    (hlo : lo ≤ μ) (hhi : μ ≤ ∫ x, parentClipCutoff (P x) lo hi ∂ν) :
    ∃ θ ∈ scores, ∃ p : ℝ, p ∈ Icc 0 1 ∧
      (∫ x, (1-p)*parentClipCutoff (scoreTieTest (P x) (W x) θ false) lo hi +
        p*parentClipCutoff (scoreTieTest (P x) (W x) θ true) lo hi ∂ν) = μ := by
  classical
  let E : Fin scores.card ≃o scores := scores.orderIsoOfFin rfl
  let R (x : Ω) (z : ℝ) : ℕ := (E.symm ⟨W x z,hS x z⟩).val
  have hRank (x : Ω) (z : ℝ) : R x z < scores.card := (E.symm _).isLt
  have hRm (z : ℝ) : Measurable (fun x => R x z) := by
    letI : MeasurableSpace scores := MeasurableSpace.comap Subtype.val inferInstance
    haveI : MeasurableSingletonClass scores := ⟨fun y => by
      refine ⟨{(y:ℝ)},measurableSet_singleton _,?_⟩
      ext x
      simp only [mem_preimage,mem_singleton_iff]
      exact Subtype.val_injective.eq_iff⟩
    exact (measurable_of_finite (fun y : scores => (E.symm y).val)).comp ((hWm z).subtype_mk (h := fun x => hS x z))
  have hRa (x : Ω) : Antitone (R x) := by
    intro z z' h
    exact E.symm.monotone (hW x h)
  have hI (j : ℕ) : Integrable (fun x => rankedScoreCutoff (P x) (R x) lo hi j) ν := by
    have hh : Measurable (fun x => rankedScoreCutoff (P x) (R x) lo hi j) :=
      measurable_parent_clip_cutoff (fun x z => P x z ∧ j ≤ R x z) lo hi hlohi
        (fun x _ _ h hp => ⟨hP x h hp.1,hp.2.trans (hRa x h)⟩)
        (fun z => (hPm z).inter (measurableSet_le measurable_const (hRm z)))
    refine (integrable_const (|lo|+|hi|)).mono' hh.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    have hb := ranked_score_cutoff_mem (P := P x) (rank := R x) hlohi j
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [hb.1,le_abs_self (-lo),abs_neg lo,abs_nonneg hi],
      by linarith [hb.2,le_abs_self hi,abs_nonneg lo]⟩
  obtain ⟨j,hj,p,hp,he⟩ := measured_ranked_score_cap_mean ν P R lo hi μ scores.card
    (Finset.card_pos.2 hs) (fun x z _ => hRank x z) hI hlo hhi
  let r : Fin scores.card := ⟨j,hj⟩
  let θ := E r
  have hgate (x : Ω) (z : ℝ) :
      ((θ:ℝ) < W x z ↔ j < R x z) ∧ (W x z = (θ:ℝ) ↔ R x z = j) := by
    constructor
    · change E r < (⟨W x z,hS x z⟩ : scores) ↔ r < E.symm ⟨W x z,hS x z⟩
      rw [← E.symm.lt_iff_lt,E.symm_apply_apply]
    · have h := E.symm.injective.eq_iff (a := ⟨W x z,hS x z⟩) (b := θ)
      rw [show θ = E r from rfl,E.symm_apply_apply] at h
      exact Subtype.val_injective.eq_iff.trans (h.symm.trans Fin.val_inj.symm)
  have hC (x : Ω) (coin : Bool) :
      parentClipCutoff (scoreTieTest (P x) (W x) θ coin) lo hi =
        parentClipCutoff (scoreRankTieTest (P x) (R x) j coin) lo hi := by
    congr 1
    funext z
    apply propext
    simp only [scoreTieTest,scoreRankTieTest,(hgate x z).1,(hgate x z).2]
  exact ⟨θ,θ.2,p,hp,by simpa only [hC] using he⟩

end
end WindowMerge
