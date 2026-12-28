module

public import Adjacent

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours
namespace Greedy
variable {V : Type} [DecidableEq V] (π : Finset V → ℝ)

lemma run_test (L : List V) (Q : Finset V) (g : Finset V → (V → ℝ) → ℝ)
    (hg : ∀ P, Measurable (g P)) :
    Measurable (fun t => g (run π t Q L) t) := by
  induction L generalizing Q with
  | nil => exact hg _
  | cons a L ih =>
    simp only [run,step]
    exact choice_meas (fun t P => g (run π t P L) t) _
      (measurableSet_le (measurable_pi_apply a) measurable_const) _ _ (ih _) (ih _)

lemma before_test (L : List V) (Q : Finset V) {v : (V → ℝ) → ℝ} (hv : Measurable v)
    (g : Finset V → (V → ℝ) → ℝ) (hg : ∀ P, Measurable (g P)) :
    Measurable (fun t => g (before π t Q (v t) L) t) := by
  induction L generalizing Q with
  | nil => exact hg _
  | cons a L ih =>
    simp only [before,step]
    refine choice_meas (fun t P => g P t) _ (measurableSet_le (measurable_pi_apply a) hv)
      _ _ ?_ (hg _)
    exact choice_meas (fun t P => g (before π t P (v t) L) t) _
      (measurableSet_le (measurable_pi_apply a) measurable_const) _ _ (ih _) (ih _)

end Greedy
namespace Clock
open Greedy
variable {V : Type} [DecidableEq V] {r : ℕ} {C : Clock r}
    {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}

lemma share_nonneg {i : V} {P S : Finset V} {v : ℝ} (hw : 0 ≤ w S)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hl : 0 < C.link T w i P v) :
    0 ≤ C.share T w i P v S := by
  have := C.hpos hv
  unfold share coeff
  split <;> positivity

lemma share_meas (C : Clock r) (T : Family V) (w : Finset V → ℝ) (i : V) (P S : Finset V)
    {v : (V → ℝ) → ℝ} (hv : Measurable v) (hu : ∀ t, v t ∈ Set.Icc (0:ℝ) 1) :
    Measurable fun t => C.share T w i P (v t) S := by
  have hh : Measurable (fun t => C.h (v t)) := by
    simp_rw [← C.dist_eq (hu _)]
    exact C.distribution.mono'.measurable.comp hv
  have hc (A : Finset V) : Measurable (fun t => C.coeff w A (v t)) :=
    measurable_const.mul (hh.pow_const _)
  have hm (Q : Finset V) : Measurable (fun t => C.total T w Q (v t)) := by
    unfold total
    apply Finset.measurable_sum
    intro A _
    by_cases ha : A ⊆ Q <;> simp only [ha,↓reduceIte]
    · exact hc A
    · exact measurable_const
  unfold share
  by_cases h : S ⊆ insert i P ∧ ¬ S ⊆ P
  · simp only [h]
    exact (hc S).div ((hm _).sub (hm _))
  · simp only [ite_eq_right h]
    exact measurable_const

def portion (C : Clock r) (T : Family V) (w π : Finset V → ℝ)
    (U : Finset V) (L : List V) (J : Finset V) (i : V) (E : ℝ → ℝ → ℝ)
    (S : Finset V) (t : V → ℝ) :=
  let D := outsideOrder U L t
  let b := threshold π t i J D
  let P := before π t J b D
  let x := π (run π t J D)
  if b < x then E b x * C.share T w i P b S else 0


def Regular (E : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Ioo (0:ℝ) 1, ContinuousOn (fun b => E b x) (Set.Icc 0 x) ∧
    AntitoneOn (fun b => E b x) (Set.Icc 0 x) ∧ E x x = 0

theorem Roots.integrable_portion [Fintype V] (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    (U : Finset V) (L : List V) {J : Finset V} (hj : J ⊆ U) {i : V} (hi : i ∈ U \ J)
    {E : ℝ → ℝ → ℝ} (hE : Regular E) {S : Finset V} (hs : S ∈ T) :
    Integrable (C.portion T w π U L J i E S) (iid C.distribution.measure) := by
  let B := L.filter (fun a => decide (a ∉ U))
  let b := fun t => threshold π t i J (outsideOrder U L t)
  let x := fun t => π (forced π U L t J)
  have hx (t) : x t ∈ Set.Ioo (0:ℝ) 1 := (hπ _).1
  have hb (t) : b t ∈ Set.Icc 0 (x t) :=
    ⟨(threshold_pos (fun A => (hπ A).1.1) _ _ _).le,
      threshold_le_root (hπ.anti hw) (schedule_ordered _ _) _ _⟩
  have hu (t) : b t ∈ Set.Icc (0:ℝ) 1 := ⟨(hb t).1,(hb t).2.trans (hx t).2.le⟩
  have hm : Measurable b := schedule_meas B
    (fun l t => threshold π t i J l) (fun l => threshold_meas π l i J)
  have he : Measurable (fun t => if b t < x t then E (b t) (x t) else 0) := by
    refine schedule_meas B (fun l t =>
      if b t < π (run π t J l) then E (b t) (π (run π t J l)) else 0) fun l => ?_
    refine run_test π l J (fun Q t => if b t < π Q then E (b t) (π Q) else 0) fun Q => ?_
    have hc := (hE _ (hπ Q).1).1.measurable_piecewise
      (g := fun _ => (0:ℝ)) continuousOn_const measurableSet_Icc
    convert Measurable.ite (measurableSet_lt hm (measurable_const (a := π Q)))
      (hc.comp hm) measurable_const using 1
    funext t
    split
    next h => simp [Set.piecewise,(hb t).1,h.le]
    next => rfl
    infer_instance
  let P := fun t => before π t J (b t) (outsideOrder U L t)
  have hk : Measurable fun t => C.share T w i (P t) (b t) S :=
    schedule_meas B (fun l t => C.share T w i (before π t J (b t) l) (b t) S)
      (fun l => before_test π l J hm (fun A t => C.share T w i A (b t) S)
        (fun A => C.share_meas T w i A S hm hu))
  have mq : Measurable (C.portion T w π U L J i E S) := by
    convert he.mul hk using 1
    funext t
    change (if b t < x t then E (b t) (x t) * C.share T w i (P t) (b t) S else 0) =
      (if b t < x t then E (b t) (x t) else 0) * _
    split <;> simp
  apply (integrable_const (∑ Q : Finset V, |E 0 (π Q)|)).mono' mq.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun t => ?_
  refine le_trans (b := |E 0 (x t)|) ?_
    (single_le_sum (f := fun Q => |E 0 (π Q)|) (fun _ _ => abs_nonneg _) (mem_univ _))
  change ‖if b t < x t then E (b t) (x t) * C.share T w i (P t) (b t) S else (0:ℝ)‖ ≤ _
  split
  next h =>
    have hn : i ∉ forced π U L t J := fun h' => (mem_sdiff.mp hi).2
      ((forced_inter π U L t hj) ▸ mem_inter.mpr ⟨h',(mem_sdiff.mp hi).1⟩)
    have hl : 0 < C.link T w i (P t) (b t) := hπ.link_pos hw i J hn h
    have ha (A) (ha : A ∈ T) := share_nonneg (hw A ha) (hu t) hl
    have hk' := (single_le_sum ha hs).trans_eq (share_total hl)
    obtain ⟨_,hd,hz⟩ := hE _ (hx t)
    have hn' : 0 ≤ E (b t) (x t) := hz ▸ hd (hb t) ⟨(hx t).1.le,le_rfl⟩ (hb t).2
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn' (ha _ hs))]
    exact (mul_le_of_le_one_right hn' hk').trans
      ((hd ⟨le_rfl,(hx t).1.le⟩ (hb t) (hb t).1).trans (le_abs_self _))
  next => simp

end Clock
end TwoColours
