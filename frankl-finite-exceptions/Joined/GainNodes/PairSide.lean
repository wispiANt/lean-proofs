module

public import Joined.GainNodes.Count2
public import Joined.GainNodes.Thin
public import Joined.WindowPair.Statements

@[expose] public section

open MeasureTheory Finset WindowMerge WindowPair
open scoped BigOperators ENNReal

namespace GainNodes
noncomputable section
attribute [local instance] finsetMeasurable

variable {d k N : ℕ} {v : Fin N → ℝ} {κ u τ R l z : ℝ} {Ψ : Path N → Path N → ℝ}

theorem moved_sub {ι' : Type} [Fintype ι'] [DecidableEq ι'] {j : ι' → Fin d}
    {F : Finset (Fin d)} (hF : ∀ i, i ∈ F ↔ ∃ i', j i' = i)
    {x : Fin d → ℝ × ℝ} (hx : ∀ i ∉ F, x i = noMark u) {s : ℝ} (hs : |s| ≤ u) (f : Fin d → Fin N) :
    (movedSlots x s).image f = (movedSlots (fun i => x (j i)) s).image fun i => f (j i) := by
  ext y
  simp only [movedSlots,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases h : i ∈ F
    · obtain ⟨i',rfl⟩ := (hF i).mp h; exact ⟨i',hi,rfl⟩
    · rw [hx i h] at hi; exact absurd hi (not_moved_noMark hs)
  · rintro ⟨i,hi,rfl⟩; exact ⟨j i,hi,rfl⟩

/-- Slots without a mark can be left out. -/
theorem sub_mean {ι' : Type} [Fintype ι'] [DecidableEq ι'] {j : ι' → Fin d}
    (hj : Function.Injective j) {F : Finset (Fin d)} (hF : ∀ i, i ∈ F ↔ ∃ i', j i' = i)
    (hΨ : Obs R Ψ) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ) (h : 4*κ*τ*u ≤ 1) (hR : R ≤ u)
    (hz : |z| ≤ u) (e : PPos d k ≃ Fin N) :
    ∫ x, Ψ (pathX pA pB e x) (pathY pA pB pO e x z) ∂flaggedLaw (slotLaw v κ u e) (noMarks u) F =
      ∫ x, Ψ (pathX (fun i => pA (j i)) (fun i => pB (j i)) e x)
        (pathY (fun i => pA (j i)) (fun i => pB (j i)) (fun i => pO (j i)) e x z)
          ∂Measure.pi fun i => slotLaw v κ u e (j i) := by
  haveI := slot_prob hκ hu hv h e
  have hp := pi_comp (fun i => if i ∈ F then slotLaw v κ u e i else Measure.dirac (noMarks u)) j hj
  have he : (Measure.pi fun i => slotLaw v κ u e (j i)) =
      (flaggedLaw (slotLaw v κ u e) (noMarks u) F).map fun x i => x (j i) := by
    unfold flaggedLaw
    refine Eq.trans ?_ hp.symm
    congr 1; funext i
    rw [ite_eq_left ((hF _).mpr ⟨i,rfl⟩)]
  rw [he,integral_map (Measurable.of_eval fun i => measurable_pi_apply _).aemeasurable
    (hΨ.path_measurable _ _ _ _ _).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [flagged_off (slotLaw v κ u e) (noMarks u) F] with x hx
  have h₁ : ∀ i ∉ F, (x i).1 = noMark u := fun i hi => by rw [hx i hi]; rfl
  have h₂ : ∀ i ∉ F, (x i).2 = noMark u := fun i hi => by rw [hx i hi]; rfl
  refine hΨ.congr _ _ _ _ (fun s hs => ?_) fun s hs => ?_
  · have hs' : |s| ≤ u := (abs_le.mpr hs).trans hR
    unfold pathX pathAt
    rw [moved_sub hF h₁ hs' fun i => e (pA i),moved_sub hF h₁ hs' fun i => e (pB i)]
  · have hs' : |s| ≤ u := (abs_le.mpr hs).trans hR
    unfold pathY pathMid midOf
    change ((_ \ (movedSlots (fun i => (x i).1) s).image fun i => e (pB i)) \
      (movedSlots (fun i => (x i).2) z).image fun i => e (pB i)) ∪
        ((movedSlots (fun i => (x i).1) s).image (fun i => e (pA i)) ∪
          (movedSlots (fun i => (x i).2) z).image fun i => e (pO i)) = _
    rw [moved_sub hF h₁ hs' fun i => e (pB i),moved_sub hF h₂ hz fun i => e (pB i),
      moved_sub hF h₁ hs' fun i => e (pA i),moved_sub hF h₂ hz fun i => e (pO i)]


theorem pair_side (hl : 0 ≤ l) (hd : ⌊l+l⌋₊ ≤ d) (hΨ : Obs R Ψ) (hκ : 0 ≤ κ) (hu : 0 ≤ u)
    (hv : ∀ x, |v x| ≤ τ) (h : 4*κ*τ*u ≤ 1) (hR : R ≤ u) (hz : |z| ≤ u) :
    ∫ x : PState d k N l, Ψ (stateA x) (fun s => stateB x s z) ∂continuousResetMergeLaw v κ l u =
      ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n*countMean d k Ψ z v κ u n := by
  have hm : Measurable fun x : PState d k N l => Ψ (stateA x) (fun s => stateB x s z) :=
    state_measurable fun r => hΨ.path_measurable (fun i : ContinuousPoolSlots d r.1 => aPos i) bPos
      oPos r.2 z
  rw [state_integral hl hκ hu hv h hm fun x => hΨ.abs_le _ _]
  refine sum_congr rfl fun n _ => congrArg (resetCountMass l n * ·) ?_
  unfold countMean slotMean
  refine av_congr fun e => ?_
  refine (sub_mean (j := fun i : ContinuousPoolSlots d n => i.1) Subtype.val_injective
    (F := univ.filter fun i : Fin d => i.val < n.val) (fun i => ?_) hΨ hκ hu hv h hR hz e).symm
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro hi; exact ⟨⟨i,by simp [slotSet,hi]⟩,rfl⟩
  · rintro ⟨i',rfl⟩
    have := i'.2
    simpa [slotSet] using this

end
end GainNodes
