module

import all Mathlib.Basic.Real.Basic
public import Chord.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The one-summand case of (I), including rigidity at a positive benchmark. -/

open MeasureTheory

namespace Chord

private theorem one_trial_candidate_zero (c l : ℝ) :
    candidate 1 c l 0 = 1 - c * l := by
  simp [candidate, binCDF]

private theorem one_trial_value {c l : ℝ} (hc : 1 ≤ c) (hl : 0 < l) :
    V 1 c l = max 0 (1 - c * l) := by
  have hcl : 0 < c * l := mul_pos (by linarith) hl
  have only_zero (k : ℕ) (hk : c * ((k : ℝ) + l) ≤ 1) : k = 0 := by
    by_contra hn
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hmul : (k : ℝ) ≤ c * (k : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
    nlinarith
  change sSup (insert 0 (candidate 1 c l '' {k : ℕ | c * ((k : ℝ) + l) ≤ (1 : ℝ)})) = _
  by_cases h : c * l ≤ 1
  · have hset : {k : ℕ | c * ((k : ℝ) + l) ≤ (1 : ℝ)} = {0} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨only_zero k, fun hk => by simpa [hk] using h⟩
    rw [hset, Set.image_singleton, one_trial_candidate_zero, csSup_pair]
  · have hset : {k : ℕ | c * ((k : ℝ) + l) ≤ (1 : ℝ)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hz := only_zero k hk
      exact h (by simpa [hz] using hk)
    simp [hset, max_eq_left (by linarith : 1 - c * l ≤ 0)]

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem iid_bound_one {c l μ : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (Y : Fin 1 → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ) :
    let b := (1 : ℕ) * μ / c - l
    let p := P.real {ω | ∑ i, Y i ω ≤ b}
    p ≤ V 1 c l ∧ (0 < V 1 c l → p = V 1 c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0, 1} : Set ℝ)) ∧
      ∃ k : ℕ, b = k ∧ c * (k + l) ≤ 1 ∧ candidate 1 c l k = V 1 c l) := by
  let y := Y 0
  let b := μ / c - l
  let A := {ω | y ω ≤ b}
  let p := P.real A
  simp only [Nat.cast_one, one_mul, Fin.sum_univ_one]
  change p ≤ V 1 c l ∧ (0 < V 1 c l → p = V 1 c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0, 1} : Set ℝ)) ∧
      ∃ k : ℕ, b = k ∧ c * (k + l) ≤ 1 ∧ candidate 1 c l k = V 1 c l)
  have hV := one_trial_value hc hl
  have hy := hrange 0
  have hy_meas : Measurable y := hmeas 0
  have hy_int : Integrable y P :=
    (integrable_const (1 : ℝ)).mono_nonneg hy_meas.aestronglyMeasurable
      (hy.mono fun _ h => h.1) (hy.mono fun _ h => h.2)
  have hc_pos : 0 < c := by linarith
  have hμ : μ = c * b + c * l := by
    dsimp [b]
    field_simp
    ring
  by_cases hb : b < 0
  · have hA_null : P A = 0 := measure_eq_zero_iff_ae_notMem.mpr <|
      hy.mono fun _ h hA => (not_le_of_gt (hb.trans_le h.1)) hA
    have hp : p = 0 := (measureReal_eq_zero_iff).mpr hA_null
    rw [hp, hV]
    exact ⟨le_max_left _ _, fun hpos heq => (hpos.ne heq).elim⟩
  · have hb0 : 0 ≤ b := le_of_not_gt hb
    have hA : MeasurableSet A := measurableSet_le hy_meas measurable_const
    have hy_le_one : μ ≤ 1 := by
      simpa [y, hmean, integral_const, probReal_univ] using
        integral_mono_ae hy_int (integrable_const (1 : ℝ)) (hy.mono fun _ h => h.2)
    have hb_lt_one : b < 1 := by
      have hcb : b ≤ c * b := by simpa using mul_le_mul_of_nonneg_right hc hb0
      nlinarith [mul_pos hc_pos hl]
    have hfeasible : c * l ≤ 1 := by nlinarith [mul_nonneg hc_pos.le hb0]
    have hV' : V 1 c l = 1 - c * l := hV.trans (max_eq_right (by linarith))
    let majorant : Ω → ℝ := fun ω => 1 - A.indicator (fun _ => 1 - b) ω
    have hmajorant_int : Integrable majorant P :=
      (integrable_const (1 : ℝ)).sub ((integrable_const (1 - b)).indicator hA)
    have hcompare : y ≤ᵐ[P] majorant := by
      filter_upwards [hy] with ω hω
      by_cases h : ω ∈ A
      · have hyb : y ω ≤ b := h
        simpa [majorant, Set.indicator_of_mem h] using hyb
      · simpa [majorant, Set.indicator_of_notMem h] using hω.2
    have hmajorant_mean : (∫ ω, majorant ω ∂P) = 1 - p * (1 - b) := by
      change (∫ ω, 1 - A.indicator (fun _ => 1 - b) ω ∂P) = _
      rw [integral_sub (integrable_const _) ((integrable_const _).indicator hA),
        integral_const, integral_indicator_const _ hA, probReal_univ]
      simp [p, smul_eq_mul]
    have hbound : μ ≤ 1 - p * (1 - b) := by
      have h := integral_mono_ae hy_int hmajorant_int hcompare
      rw [hmajorant_mean, show (∫ ω, y ω ∂P) = μ from hmean 0] at h
      exact h
    have hcoef : 0 < c - 1 + c * l := by nlinarith [mul_pos hc_pos hl]
    have hgap : (p - (1 - c * l)) * (1 - b) ≤ -b * (c - 1 + c * l) := by
      nlinarith [hμ, hbound]
    have hp : p ≤ 1 - c * l := by
      by_contra! hn
      have hpos := mul_pos (sub_pos.mpr hn) (sub_pos.mpr hb_lt_one)
      have hnonpos := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb0) hcoef.le
      linarith
    refine ⟨by simpa only [hV'] using hp, fun _ heq => ?_⟩
    have hb_zero : b = 0 := by
      rw [hV'] at heq
      by_contra hn
      have hstrict := mul_neg_of_neg_of_pos (neg_neg_of_pos (lt_of_le_of_ne hb0 (Ne.symm hn))) hcoef
      rw [heq, sub_self, zero_mul] at hgap
      linarith
    have hsame : (∫ ω, y ω ∂P) = ∫ ω, majorant ω ∂P := by
      rw [hmajorant_mean, show (∫ ω, y ω ∂P) = μ from hmean 0, heq, hV', hμ, hb_zero]
      ring
    have hsame_ae := (integral_eq_iff_of_ae_le hy_int hmajorant_int hcompare).mp hsame
    refine ⟨?_, 0, by simpa using hb_zero, by simpa using hfeasible, ?_⟩
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      filter_upwards [hsame_ae] with ω hω
      change y ω ∈ ({0, 1} : Set ℝ)
      change y ω = majorant ω at hω
      rw [hω]
      by_cases h : ω ∈ A
      · simp [majorant, Set.indicator_of_mem h, hb_zero]
      · simp [majorant, Set.indicator_of_notMem h]
    · rw [one_trial_candidate_zero, hV']

end Chord
