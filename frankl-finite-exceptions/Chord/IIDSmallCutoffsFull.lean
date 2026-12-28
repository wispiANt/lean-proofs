module

import all Mathlib.Basic.Real.Basic
public import Chord.SmallQuotaBenchmark
public import Chord.IIDSmallCutoffCondition

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Chord

private theorem iid_cutoff_one_le {d : ℕ} (hd : 3 ≤ d) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hs : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1)
    {z : ℝ} (hz : (∫ y, y ∂ν) = z) (hμ : z ∈ Icc 0 1) (hz₀ : 1 < (d : ℝ)*z) :
    iidLowerTail d ν 1 ≤ max (binCDF d 0 (z-1/(d : ℝ))) (binCDF d 1 z) := by
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hzpos : 0 < z := pos_of_mul_pos_right (zero_lt_one.trans hz₀) hd₀.le
  rcases hμ.2.eq_or_lt with rfl | hz₁
  · have hvar := variance_deficit ν id measurable_id hs hz
    have he : (∫ y, (id y-1)^2 ∂ν) = 1*(1-1) := le_antisymm hvar.1
      (by simpa using integral_nonneg (μ := ν) fun y => sq_nonneg (id y-1))
    have hB := hvar.2.mp he
    change (iidSumLaw d ν).real (Iic (1 : ℝ)) ≤ _
    rw [iidSumLaw_eq_binomial d ν (1 : I) hB hz]
    have hh := lowerTail_binomial (d := d) (k := 1) (by omega) (1 : I)
      (b := (1 : ℝ)) (by norm_num) (by norm_num)
    rw [hh]
    exact le_max_right _ _
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hn : 1 < n := by omega
  let δ := ((n+1 : ℕ) : ℝ)*z-1
  have hδ₀ : 0 < δ := sub_pos.mpr hz₀
  by_cases hδ₁ : 1 ≤ δ
  · exact ((iidIntegerDeficitGeOne hn.le ν hs hz hzpos hz₁ hδ₁).1).trans (le_max_right _ _)
  · have h := (iidIntegerDeficitLtOne_star hn ν hs hz hzpos hz₁ hδ₀ (lt_of_not_ge hδ₁)).1
    obtain ⟨k,hk,hS⟩ := exists_quotaStar_rank (n+1) 1 δ
    have h1 : ((1 : ℝ)+δ)/(n+1 : ℕ) = z := by
      dsimp only [δ]
      rw [show 1+(((n+1 : ℕ) : ℝ)*z-1) = ((n+1 : ℕ) : ℝ)*z by ring,
        mul_div_cancel_left₀ _ hd₀.ne']
    have h0 : ((0 : ℝ)+δ)/(n+1 : ℕ) = z-1/(n+1 : ℕ) := by
      dsimp only [δ]
      rw [zero_add,sub_div,mul_div_cancel_left₀ _ hd₀.ne']
    change iidLowerTail (n+1) ν 1 ≤ quotaStar (n+1) 1 δ at h
    rw [hS] at h
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [Nat.cast_zero,h0] at h
      exact h.trans (le_max_left _ _)
    · rw [Nat.cast_one,h1] at h
      exact h.trans (le_max_right _ _)

theorem iid_bound_small_cutoff_strict {d : ℕ} (hd : 3 ≤ d)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ y ∂ρ, y ∈ Icc (0 : ℝ) 1)
    {m b c l : ℝ} (hm : (∫ y, y ∂ρ) = m) (hb : b ∈ Ioo 0 1)
    (hc : 1 ≤ c) (hl : 0 < l) (hdef : (d : ℝ)*m = c*(b+l)) :
    iidLowerTail d ρ b < V d c l := by
  let a := ρ.real (Iic b)
  have hmass : a ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  obtain ⟨hzero,hpos⟩ := iid_cutoff_condition (by omega : 0 < d) ρ hρ hb.1
  rcases hmass.1.eq_or_lt with he | ha
  · rw [hzero he.symm]
    have hm₁ := (show UnitLaw m from ⟨ρ,inferInstance,hρ,hm⟩).mean_mem.2
    apply V_pos_of_deficit_lt_dim hc hl
    have hh := mul_le_mul_of_nonneg_left hm₁ (Nat.cast_nonneg d)
    have hh' := mul_pos (zero_lt_one.trans_le hc) hb.1
    linarith only [hh,hh',hdef]
  obtain ⟨ν,hν,hνS,hM,hP⟩ := hpos ha
  let := hν
  let z := ∫ y, y ∂ν
  have hz : z ∈ Icc 0 1 := (show UnitLaw z from ⟨ν,inferInstance,hνS,rfl⟩).mean_mem
  have hpν : iidLowerTail d ν 1 ≤ 1 := by
    change (iidSumLaw d ν).real (Iic (1 : ℝ)) ≤ 1
    exact measureReal_le_one
  apply small_cutoff_bound_of_condition hd ⟨ha,hmass.2⟩ hz hb hc hl (hm ▸ hM) hdef
  · rw [hP]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpν (pow_nonneg ha.le d)
  · intro hcond
    rw [hP]
    exact mul_le_mul_of_nonneg_left (iid_cutoff_one_le hd ν hνS rfl hz hcond) (pow_nonneg ha.le d)

end Chord
