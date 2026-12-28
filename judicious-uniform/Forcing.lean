module

public import Process
public import Partition

@[expose] public section

open Finset MeasureTheory TwoColours TwoColours.Greedy
noncomputable section
namespace AllColours
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
  {C : Clock r} {T : Family V} {W : Finset V → ℝ} {π : Finset V → ℝ}

theorem forcing (roots : C.Roots T W π) (hw : ∀ S ∈ T, 0 ≤ W S)
    (S : Finset V) (L : List V) (cover : ∀ i ∈ S, i ∈ L) :
    (∫ t, forcedWeight C π S (outcome π L t) ∂iid C.distribution.measure) ≤ 1 := by
  let μ := C.distribution.measure
  let M := iid (V := V) μ
  let F := fun t => forcedWeight C π S (outcome π L t)
  have anti := roots.anti hw
  have bounds (σ : V → ℝ) : (∫ t, F (resample S σ t) ∂M) ∈ Set.Icc (0:ℝ) 1 := by
    let p := π (forced π S L σ S)
    have ph : 0 < C.h p := C.hpos (Set.Ioo_subset_Icc_self (roots _).1)
    let E := event π S L σ S
    have eq : (fun t => F (resample S σ t)) =
        E.indicator (fun _ => 1 / C.h p ^ S.card) := by
      funext t
      have iff : t ∈ E ↔ S ⊆ outcome π L (resample S σ t) := inter_eq_right
      by_cases h : t ∈ E
      · rw [Set.indicator_of_mem h]
        unfold F forcedWeight
        rw [ite_eq_left (iff.mp h),outcome_forced π anti S L cover σ t h]
      · rw [Set.indicator_of_notMem h]
        exact ite_eq_right (mt iff.mpr h)
    rw [eq,integral_indicator_const _ (event_meas π S L σ S),smul_eq_mul]
    have h : M.real E ≤ C.h p ^ S.card := by
      simpa only [show S \ S = ∅ by simp,prod_empty,mul_one] using!
        conditional_run roots hw S S σ L cover
    constructor
    · positivity
    · rw [← mul_div_assoc,mul_one]
      exact (div_le_one (by positivity)).mpr h
  rw [resample_integral μ S F (integrable_outcome μ π L (forcedWeight C π S))]
  calc
    _ ≤ ∫ _σ : V → ℝ, (1:ℝ) ∂M :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun σ => (bounds σ).1)
        (integrable_const _) (Filter.Eventually.of_forall fun σ => (bounds σ).2)
    _ = 1 := by simp [M,μ]

/-- Remaining analytic estimate for an actual sorted independent clock run. -/
def ClockBound (r : ℕ) (a b : ℝ) : Prop :=
  ∃ (C : Clock r) (H R : ℝ → ℝ),
    (∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ H p ∧ a/b-(a/b-1)*y C a p ≤ H p ∧ 0 ≤ R p ∧
      (p < C.h p → Ceiling (r-1) (p/(1-p)) (1-C.τ p) (R p / C.τ p))) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Family V) (W : Finset V → ℝ),
      (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ W S) →
      (∑ S ∈ T, W S = 1/(2^r*a^r)) →
      1 < C.total T W ∅ 1 → ∀ π, C.Roots T W π → ∀ U ∈ T,
        (∫ t, let Q := outcome π (T.biUnion id).toList t
              H (π Q) * unitBlue C R b T W π Q U ∂iid C.distribution.measure) ≤ 1

theorem process {a b : ℝ} (h : ClockBound r a b) : ProcessBound r a b := by
  obtain ⟨C,H,R,hp,blue⟩ := h
  refine ⟨C,H,R,hp,?_⟩
  intro V _ _ T W ht hw total large π roots
  let A := T.biUnion id
  let M := iid (V := V) C.distribution.measure
  let μ := fun Q => M.real {t | outcome π A.toList t = Q}
  refine ⟨A.powerset,μ,fun _ _ => measureReal_nonneg,?_,?_,?_⟩
  · simpa [μ,M] using (finite_outcome M π A (fun _ => 1)).symm
  · intro S hS
    rw [← finite_outcome M π A (forcedWeight C π S)]
    exact forcing roots hw S A.toList fun i hi =>
      mem_toList.mpr (mem_biUnion.mpr ⟨S,hS,hi⟩)
  · intro U hu
    rw [← finite_outcome M π A (fun Q => H (π Q) * unitBlue C R b T W π Q U)]
    exact blue V T W ht hw total large π roots U hu

theorem of_clocks
    (equal : ∀ r : ℕ, 4 ≤ r → TwoColours.Balanced r)
    (unequal : ∀ r : ℕ, 4 ≤ r → ∀ a b : ℝ, 0 < a → 0 < b → a+b = 1 →
      4/3 ≤ a/b → a/b ≤ 2 → ClockBound r a b) : Statement :=
  of_joints equal fun r hr a b ha hb hs hl hu =>
    terminal hr ha hb (process (unequal r hr a b ha hb hs hl hu))

end AllColours
