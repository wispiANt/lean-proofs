module

public import Joined.WindowMerge.FiniteMeasureMixture
public import Joined.WindowPair.TrialMeasurable

@[expose] public section

/-! The law of a trial as a mixture over the count and the uniform order. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable

variable {d k N : ℕ} {l u κ τ : ℝ} {v : Fin N → ℝ}

/-- The law of the marks given the count and the order. -/
noncomputable def markLaw (v : Fin N → ℝ) (κ u : ℝ) {J : Finset (Fin d)}
    (e : PPos d k ≃ Fin N) : Measure (J → (ℝ × ℝ) × (ℝ × ℝ)) :=
  Measure.pi fun i => tripleLaw v κ u (e (aPos i)) (e (bPos i)) (e (oPos i))

theorem gap_AB (v : Fin N → ℝ) (r : ContinuousMergeReference d N (Fin 0) (Fin 0) (Fin k) l)
    (i : ContinuousPoolSlots d r.1) :
    continuousPoolGap v (continuousMergeReferenceOrder (mergeABOrder d (Fin 0) (Fin 0) (Fin k)) r) i =
      max (v (r.2 (aPos i))-v (r.2 (bPos i))) 0 := by
  have hi : i.1.val < d := i.1.isLt
  unfold continuousPoolGap poolSlot
  rw [dite_eq_left hi]
  rfl

theorem gap_BO (v : Fin N → ℝ) (r : ContinuousMergeReference d N (Fin 0) (Fin 0) (Fin k) l)
    (i : ContinuousPoolSlots d r.1) :
    continuousPoolGap v (continuousMergeReferenceOrder (mergeBOOrder d (Fin 0) (Fin 0) (Fin k)) r) i =
      max (v (r.2 (bPos i))-v (r.2 (oPos i))) 0 := by
  have hi : i.1.val < d := i.1.isLt
  unfold continuousPoolGap poolSlot
  rw [dite_eq_left hi]
  rfl

theorem mergeLaw_eq (v : Fin N → ℝ) (κ l u : ℝ) :
    continuousResetMergeLaw (K := d) (A := Fin 0) (B := Fin 0) (O := Fin k) v κ l u =
      finitePathMixture (continuousMergeWeight l) fun r => markLaw v κ u r.2 := by
  unfold continuousResetMergeLaw markLaw tripleLaw
  simp only [gap_AB,gap_BO,Pi.neg_apply]

theorem markLaw_probability (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ)
    (h : 4*κ*τ*u ≤ 1) {J : Finset (Fin d)} (e : PPos d k ≃ Fin N) :
    IsProbabilityMeasure (markLaw (J := J) v κ u e) := by
  have := triple_probability (v := v) hκ hu hv h
  unfold markLaw; infer_instance

theorem mergeWeight_nonneg (hl : 0 ≤ l)
    (r : ContinuousMergeReference d N (Fin 0) (Fin 0) (Fin k) l) :
    0 ≤ continuousMergeWeight l r :=
  div_nonneg (reset_count_mass_nonneg l hl _) (Nat.cast_nonneg _)

theorem mergeWeight_sum [Nonempty (PPos d k ≃ Fin N)] :
    ∑ r : ContinuousMergeReference d N (Fin 0) (Fin 0) (Fin k) l, continuousMergeWeight l r = 1 := by
  rw [Fintype.sum_prod_type,← reset_count_mass_sum l]
  refine sum_congr rfl fun n _ => ?_
  simp only [continuousMergeWeight]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀]
  exact_mod_cast Fintype.card_ne_zero

theorem mergeLaw_probability [Nonempty (PPos d k ≃ Fin N)] (hl : 0 ≤ l) (hκ : 0 ≤ κ)
    (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ) (h : 4*κ*τ*u ≤ 1) :
    IsProbabilityMeasure
      (continuousResetMergeLaw (K := d) (A := Fin 0) (B := Fin 0) (O := Fin k) v κ l u) := by
  rw [mergeLaw_eq]
  have := fun r : ContinuousMergeReference d N (Fin 0) (Fin 0) (Fin k) l =>
    markLaw_probability (k := k) (J := slotSet d (range r.1.val)) hκ hu hv h r.2
  exact finite_path_mixture_prob _ _ (mergeWeight_nonneg hl) mergeWeight_sum

theorem trialLaw_probability [Nonempty (PPos d k ≃ Fin N)] (hl : 0 ≤ l) (hκ : 0 ≤ κ)
    (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ) (h : 4*κ*τ*u ≤ 1) :
    IsProbabilityMeasure (trialLaw d k v κ l u) := by
  have := mergeLaw_probability (d := d) (k := k) hl hκ hu hv h
  unfold trialLaw; infer_instance

/-- The mean of a function of the path. -/
theorem state_integral (hl : 0 ≤ l) (hκ : 0 ≤ κ)
    (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ) (h : 4*κ*τ*u ≤ 1) {F : PState d k N l → ℝ}
    (hF : Measurable F) {D : ℝ} (hD : ∀ x, |F x| ≤ D) :
    (∫ x, F x ∂continuousResetMergeLaw v κ l u) =
      ∑ n, resetCountMass l n*av fun e : PPos d k ≃ Fin N => ∫ x, F ⟨(n,e),x⟩ ∂markLaw v κ u e := by
  have hI : Integrable F (continuousResetMergeLaw v κ l u) := by
    rcases isEmpty_or_nonempty (PPos d k ≃ Fin N) with hE|hE
    · have : IsEmpty (PState d k N l) := ⟨fun x => hE.false x.1.2⟩
      exact Integrable.of_isEmpty
    · have := mergeLaw_probability (d := d) (k := k) hl hκ hu hv h
      exact integrable_of_abs_le hF hD
  rw [mergeLaw_eq] at hI ⊢
  have := fun r : ContinuousMergeReference d N (Fin 0) (Fin 0) (Fin k) l =>
    markLaw_probability (k := k) (J := slotSet d (range r.1.val)) hκ hu hv h r.2
  unfold finitePathMixture at hI ⊢
  have hm (r : ContinuousMergeReference d N (Fin 0) (Fin 0) (Fin k) l) :
      Measurable fun x => F ⟨r,x⟩ := hF.comp (measurable_sigma_mk_path r)
  rw [integral_sum_measure hI]
  · rw [tsum_fintype,Fintype.sum_prod_type]
    refine sum_congr rfl fun n _ => ?_
    unfold av
    rw [mul_div_assoc',mul_sum,sum_div]
    refine sum_congr rfl fun e _ => ?_
    unfold scaleContinuousMarks
    rw [integral_smul_measure,ENNReal.toReal_ofReal (mergeWeight_nonneg hl _),
      integral_map (measurable_sigma_mk_path _).aemeasurable hF.aestronglyMeasurable]
    simp only [continuousMergeWeight,smul_eq_mul]
    ring

end WindowPair
