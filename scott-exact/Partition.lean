module

public import Resample

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours.Greedy
variable {V : Type} [Fintype V] [DecidableEq V] (π : Finset V → ℝ)

def outsideOrder (U : Finset V) (L : List V) (σ : V → ℝ) :=
  schedule σ (L.filter (fun i => decide (i ∉ U)))

def forced (U : Finset V) (L : List V) (σ : V → ℝ) (J : Finset V) :=
  run π σ J (outsideOrder U L σ)

def event (U : Finset V) (L : List V) (σ : V → ℝ) (J : Finset V) :=
  {t | outcome π L (resample U σ t) ∩ U = J}

omit [Fintype V] in
lemma outcome_forced (anti : Antitone π) (U : Finset V) (L : List V)
    (cover : ∀ i ∈ U, i ∈ L) (σ t : V → ℝ) {J : Finset V} (he : t ∈ event π U L σ J) :
    outcome π L (resample U σ t) = forced π U L σ J := by
  let τ := resample U σ t
  let B := L.filter (fun i => decide (i ∉ U))
  have h (a : V) (ha : a ∈ B) : τ a = σ a :=
    ite_eq_right (of_decide_eq_true (List.mem_filter.mp ha).2)
  have hr := (rectangle anti (schedule_ordered τ L) U J
    (fun i hi => (schedule_mem _ _ _).mpr (cover i hi)) (disjoint_empty_right U) he).1
  rw [schedule_filter,schedule_congr B h,union_empty] at hr
  exact hr.symm.trans (outside π _ (fun a ha => h a ((schedule_mem _ _ _).mp ha)) J).1

omit [Fintype V] in
lemma event_meas (U : Finset V) (L : List V) (σ : V → ℝ) (J : Finset V) :
    MeasurableSet (event π U L σ J) := by
  have h : Measurable (fun t => resample U σ t) :=
    (resample_meas U).comp (measurable_const.prodMk measurable_id)
  exact measurableSet_setOfPred.mpr ((outcome_meas π L (fun P => P ∩ U = J)).comp h)

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

def chance (U : Finset V) (L : List V) (σ : V → ℝ) (J : Finset V) :=
  (iid μ).real (event π U L σ J)

/-- Exact conditional expectation as a finite sum over the accepted
part of U. No independence conditional on acceptance is used. -/
theorem partition (anti : Antitone π) (U : Finset V) (L : List V)
    (cover : ∀ i ∈ U, i ∈ L) (σ : V → ℝ) (g : Finset V → ℝ) :
    (∫ t, g (outcome π L (resample U σ t)) ∂iid μ) =
      ∑ J ∈ U.powerset, chance π μ U L σ J * g (forced π U L σ J) := by
  let F := fun J => (event π U L σ J).indicator (fun _ => g (forced π U L σ J))
  have he : (fun t => g (outcome π L (resample U σ t))) = fun t => ∑ J ∈ U.powerset, F J t := by
    funext t
    let J := outcome π L (resample U σ t) ∩ U
    have hj : J ∈ U.powerset := mem_powerset.mpr inter_subset_right
    have ht : t ∈ event π U L σ J := rfl
    rw [sum_eq_single_of_mem J hj]
    · unfold F
      rw [Set.indicator_of_mem ht,outcome_forced π anti U L cover σ t ht]
    · intro S _ hS
      exact Set.indicator_of_notMem (s := event π U L σ S) (a := t) (fun h => hS (Eq.symm h)) (fun _ => g (forced π U L σ S))
  rw [he,integral_finsetSum _ (fun J _ =>
    (integrable_const _).indicator (event_meas π U L σ J))]
  exact sum_congr rfl fun J _ => integral_indicator_const _ (event_meas π U L σ J)

theorem condition_integral (anti : Antitone π) (U : Finset V) (L : List V)
    (cover : ∀ i ∈ U, i ∈ L) (g : Finset V → ℝ) :
    (∫ t, g (outcome π L t) ∂iid μ) = ∫ σ,
      ∑ J ∈ U.powerset, chance π μ U L σ J * g (forced π U L σ J) ∂iid μ := by
  rw [resample_integral μ U _ (integrable_outcome μ π L g)]
  simp_rw [partition π μ anti U L cover]

end TwoColours.Greedy
