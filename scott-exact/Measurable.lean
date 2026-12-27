module

public import Order
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Finset
noncomputable section
namespace TwoColours.Greedy
variable {V : Type} {X : Type} [MeasurableSpace X]

lemma choice_meas {Y : Type} (f : (V → ℝ) → Y → X)
    (p : (V → ℝ) → Prop) [DecidablePred p] (hp : MeasurableSet {t | p t})
    (a b : (V → ℝ) → Y) (ha : Measurable fun t => f t (a t))
    (hb : Measurable fun t => f t (b t)) :
    Measurable fun t => f t (if p t then a t else b t) := by
  convert Measurable.ite hp ha hb using 1
  funext t
  split <;> rfl
  infer_instance

lemma place_meas (a : V) (L : List V) (f : List V → (V → ℝ) → X)
    (h : ∀ l, Measurable (f l)) :
    Measurable (fun t => f (place t a L) t) := by
  induction L generalizing f with
  | nil => exact h _
  | cons b L ih =>
    simp only [place]
    exact choice_meas (fun t l => f l t) _ (measurableSet_le (measurable_pi_apply a) (measurable_pi_apply b)) _ _
      (h _) (ih (fun l => f (b::l)) (fun _ => h _))

lemma schedule_meas (L : List V) (f : List V → (V → ℝ) → X)
    (h : ∀ l, Measurable (f l)) :
    Measurable (fun t => f (schedule t L) t) := by
  induction L generalizing f with
  | nil => exact h _
  | cons a L ih =>
    exact ih (fun l t => f (place t a l) t) (fun l => place_meas a l f h)

variable [DecidableEq V] (π : Finset V → ℝ)

lemma run_meas (L : List V) (Q : Finset V) (g : Finset V → X) :
    Measurable (fun t => g (run π t Q L)) := by
  induction L generalizing Q with
  | nil => simp only [run]; exact measurable_const
  | cons a L ih =>
    simp only [run,step]
    exact choice_meas (fun t P => g (run π t P L)) _ (measurableSet_le (measurable_pi_apply a) measurable_const) _ _
      (ih _) (ih _)

lemma outcome_meas (L : List V) (g : Finset V → X) :
    Measurable (fun t => g (outcome π L t)) :=
  schedule_meas L (fun l t => g (run π t ∅ l)) (fun l => run_meas π l _ g)

lemma threshold_meas (L : List V) (i : V) (Q : Finset V) :
    Measurable (fun t => threshold π t i Q L) := by
  induction L generalizing Q with
  | nil => exact measurable_const
  | cons a L ih =>
    simp only [threshold,step]
    exact measurable_const.min ((measurable_pi_apply a).max
      (choice_meas (fun t P => threshold π t i P L) _ (measurableSet_le (measurable_pi_apply a) measurable_const) _ _ (ih _) (ih _)))

lemma contained (L : List V) (t : V → ℝ) (U : Finset V) (h : ∀ i ∈ L, i ∈ U) :
    outcome π L t ⊆ U := by
  suffices ∀ l : List V, (∀ i ∈ l, i ∈ U) → ∀ Q ⊆ U, run π t Q l ⊆ U from
    this (schedule t L) (fun i hi => h i ((schedule_mem _ _ _).mp hi)) ∅ (empty_subset _)
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons a l ih =>
    intro hl Q hq
    rw [run]
    apply ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    unfold step
    split
    · exact insert_subset (hl _ (by simp)) hq
    · exact hq

end TwoColours.Greedy
