module

public import FranklWangUniform.Budget
public import FranklWangUniform.SurplusSum

@[expose] public section

namespace FranklWangUniform

open Finset

noncomputable section

variable {p : EndpointParameters} (T : TailData p)

theorem tightness_of_shifted_maximum (count : MissingSetCount) (localBound : LocalScoreBound)
    (doubleBound : DoubleSectionSurplus) (he : T.H.card = (p.n - 2).choose p.d) :
    T.double = ∅ ∧ T.BasePartition ∧ ∀ x ∈ T.single, T.surplus x = 0 := by
  have hd : (0 : ℚ) < p.d := by exact_mod_cast (by have := p.two_le_d; omega : 0 < p.d)
  have hq : (0 : ℚ) < p.q := by
    exact_mod_cast (by unfold EndpointParameters.q; have := p.two_le_d; omega : 0 < p.q)
  have hf : (0 : ℚ) < (p.q : ℚ) / p.d := div_pos hq hd
  have hs : (0 : ℚ) ≤ ∑ x ∈ T.single, T.surplus x :=
    sum_nonneg fun x hx => sub_nonneg.mpr (T.active_surplus_nonneg localBound hx)
  have hcount := (count T).1
  have hsum :
      ((p.q : ℚ) / p.d) * (∑ x ∈ T.single, T.surplus x) =
      ((p.q : ℚ) / p.d) * (∑ x ∈ T.single, T.phi (T.tail \ x)) - 2 * T.single.card := by
    have hscale : ((p.q : ℚ) / p.d) * (2 * p.d / (p.q : ℚ)) = 2 := by field_simp
    simp only [TailData.surplus, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub]
    congr 1
    rw [mul_left_comm, hscale, mul_comm]
  have hb := sectionBudget T
  rw [he] at hb
  have hle : ((p.q : ℚ) / p.d) * (∑ x ∈ T.single, T.surplus x) ≤ (T.double.card : ℚ) := by
    rw [hsum]
    linarith only [hcount, hb]
  have hz : T.double = ∅ := by
    by_contra! hn
    have hn' := hn
    have h' := mul_lt_mul_of_pos_left (summed_surplus_strict T localBound doubleBound hn') hf
    have hscale : ((p.q : ℚ) / p.d) * (p.d / (p.q : ℚ)) = 1 := by field_simp
    rw [← mul_assoc, hscale, one_mul] at h'
    exact (not_lt_of_ge hle) h'
  have hz' : (T.double.card : ℚ) = 0 := by simp [hz]
  rw [hz'] at hle hb
  have hzSum : ∑ x ∈ T.single, T.surplus x = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hf) hs
  refine ⟨hz, ?_, ?_⟩
  · refine (count T).2 (le_antisymm hcount ?_)
    rw [hzSum, mul_zero] at hsum
    linarith only [hb, hsum]
  · intro x hx
    exact (sum_eq_zero_iff_of_nonneg
      (fun a ha => sub_nonneg.mpr (T.active_surplus_nonneg localBound ha))).mp hzSum x hx

end

end FranklWangUniform
