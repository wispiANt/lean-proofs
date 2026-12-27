module

public import Resample
public import Link

@[expose] public section

/-! Average the remaining clock tests in the payment for a link.
The integration measure can include a density and an interval restriction. -/
open Finset MeasureTheory
noncomputable section
namespace TwoColours.Clock
open Greedy
variable {V : Type} [DecidableEq V] [Fintype V] {r : ℕ} (C : Clock r)

def byTime (F : Finset V) (v : ℝ) := {t : V → ℝ | ∀ i ∈ F, t i ≤ v}

omit [Fintype V] [DecidableEq V] in
lemma byTime_meas [Countable V] (F : Finset V) (v : ℝ) : MeasurableSet (byTime F v) := by
  unfold byTime
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply _) measurable_const

lemma byTime_prob (F : Finset V) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (iid C.distribution.measure).real (byTime F v) = C.h v ^ F.card := by
  let s := fun i => if i ∈ F then Set.Iic v else Set.univ
  have he : byTime F v = Set.univ.pi s := by
    ext t
    rw [Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i ∈ F
      · rw [show s i = Set.Iic v from ite_eq_left hi]; exact h i hi
      · simp [s,hi]
    · intro h i hi; simpa [s,hi] using h i
  rw [he,measureReal_def,iid,Measure.pi_pi,ENNReal.toReal_prod,← prod_const]
  symm
  calc
    _ = ∏ i ∈ F, (C.distribution.measure (s i)).toReal :=
      prod_congr rfl fun i hi => by simp only [s,hi,↓reduceIte,C.cdf hv]
    _ = _ := prod_subset (subset_univ _) fun i _ hi => by simp [s,hi]

lemma tests_integrable (F : Finset V) {ν : Measure ℝ} [SFinite ν]
    {g : ℝ → ℝ} (hg : Integrable g ν) :
    Integrable (Function.uncurry (fun t v =>
      (byTime F v).indicator (fun _ => g v) t)) ((iid C.distribution.measure).prod ν) := by
  let E := {p : (V → ℝ) × ℝ | ∀ i ∈ F, p.1 i ≤ p.2}
  have hm : MeasurableSet E := by
    unfold E
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_pi_apply _).comp measurable_fst) measurable_snd
  have hi := (hg.comp_snd (iid (V := V) C.distribution.measure)).indicator hm
  have h : Integrable (Function.uncurry (fun t v =>
      (byTime F v).indicator (fun _ => g v) t)) ((iid C.distribution.measure).prod ν) := by
    convert hi using 1
    funext x
    by_cases hx : ∀ i ∈ F, x.1 i ≤ x.2
    · exact (Set.indicator_of_mem (show x.1 ∈ byTime F x.2 from hx) (fun _ => g x.2)).trans
        (Set.indicator_of_mem (show x ∈ E from hx) (fun p => g p.2)).symm
    · exact (Set.indicator_of_notMem (show x.1 ∉ byTime F x.2 from hx) (fun _ => g x.2)).trans
        (Set.indicator_of_notMem (show x ∉ E from hx) (fun p => g p.2)).symm
  exact h

/-- The precise h(v)^|F| factor of Section 5. -/
theorem average (F : Finset V) {ν : Measure ℝ} [SFinite ν]
    (hν : ∀ᵐ v ∂ν, v ∈ Set.Icc (0:ℝ) 1) {g : ℝ → ℝ} (hg : Integrable g ν) :
    (∫ t, ∫ v, (byTime F v).indicator (fun _ => g v) t ∂ν ∂iid C.distribution.measure) =
      ∫ v, C.h v ^ F.card * g v ∂ν := by
  have h := C.tests_integrable F hg
  rw [integral_integral_swap h]
  apply integral_congr_ae
  filter_upwards [hν] with v hv
  rw [integral_indicator_const _ (byTime_meas F v), C.byTime_prob F hv,smul_eq_mul]

end TwoColours.Clock
