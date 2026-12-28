module

public import Chord.IndependentBaseCases
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Chord.IndependentZeroQuota
public import Chord.IndependentMerge

@[expose] public section

/-! A deletion or merger at positive deficit is strictly suboptimal
when the benchmark in the reduced dimension is strictly smaller. -/

open MeasureTheory Set

namespace Chord

theorem independentLowerTail_of_negative {d : ℕ} {m : Fin d → ℝ}
    (μ : ∀ i, UnitLaw (m i)) {b : ℝ} (hb : b < 0) : independentLowerTail μ b = 0 := by
  let P := Measure.pi (fun i => (μ i).measure)
  have h (i : Fin d) : ∀ᵐ y ∂P, 0 ≤ y i :=
    (measurePreserving_eval (fun j => (μ j).measure) i).quasiMeasurePreserving.ae
      ((μ i).support.mono fun _ ht => ht.1)
  have hnull : P {y : Fin d → ℝ | ∑ i, y i ≤ b} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_all_iff.mpr h] with y hy
    exact (show b < ∑ i, y i from hb.trans_le (Finset.sum_nonneg (fun i _ => hy i))).not_ge
  change (P _).toReal = 0
  rw [hnull,ENNReal.toReal_zero]

theorem independentLowerTail_of_deficit_at_least_dimension {d : ℕ} (hd : 0 < d)
    {m : Fin d → ℝ} (μ : ∀ i, UnitLaw (m i)) {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hdef : (d : ℝ) ≤ (∑ i, m i)-c*b) : independentLowerTail μ b = 0 := by
  have hsum : (∑ i, m i) ≤ (d : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => (μ i).mean_mem.2
      _ = _ := by simp
  have hb₀ : b = 0 := by
    by_contra hh
    linarith only [hdef,hsum,mul_pos hc (hb.lt_of_ne (Ne.symm hh))]
  have htot : (∑ i, m i) = d := by rw [hb₀,mul_zero,sub_zero] at hdef; exact le_antisymm hsum hdef
  have hclear (i : Fin d) : m i = 1 := by
    by_contra hn
    have hs : (∑ i, m i) < ∑ _i : Fin d, (1 : ℝ) :=
      Finset.sum_lt_sum (fun j _ => (μ j).mean_mem.2)
        ⟨i, Finset.mem_univ i, (μ i).mean_mem.2.lt_of_ne hn⟩
    simp only [htot,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,lt_self_iff_false] at hs
  have hq (i : Fin d) : (μ i).measure.real {0} = 0 := by
    have h := (measure_zero_le_of_unit_range (μ i).measure id measurable_id
      (μ i).support (μ i).mean).1
    have he : 1-m i = 0 := sub_eq_zero.mpr (hclear i).symm
    exact le_antisymm (he ▸ h) measureReal_nonneg
  rw [hb₀,independentLowerTail_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0,hd⟩ : Fin d)) (hq _)

end Chord
