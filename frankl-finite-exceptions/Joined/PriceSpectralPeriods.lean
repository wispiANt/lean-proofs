module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! Uniform measure bounds for places where an oscillating cosine is near one. -/

open Set Finset MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

theorem price_cosine_superlevel_near_period {x a : ℝ} (ha : 0 ≤ a)
    (hx : Real.cos a < Real.cos x) : ∃ k : ℤ, |x-(k:ℝ)*(2*Real.pi)| < a := by
  let k := round (x/(2*Real.pi))
  refine ⟨k,?_⟩
  have hp : 0 < 2*Real.pi := by positivity
  have h := abs_sub_round (x/(2*Real.pi))
  change |x/(2*Real.pi)-(k:ℝ)| ≤ 1/2 at h
  rw [show x/(2*Real.pi)-(k:ℝ) = (x-(k:ℝ)*(2*Real.pi))/(2*Real.pi) by field_simp,
    abs_div,abs_of_pos hp,div_le_iff₀ hp] at h
  have h' : |x-(k:ℝ)*(2*Real.pi)| ≤ Real.pi := by linarith only [h]
  by_contra! hn
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi ha h' hn
  rw [Real.cos_abs,Real.cos_sub_int_mul_two_pi] at hcos
  exact not_le_of_gt hx hcos

theorem price_cosine_superlevel_volume (s a : ℝ) (hs : 1 ≤ s) (ha : 0 < a) (ha₁ : a ≤ 1) :
    (volume : Measure ℝ) {x | x ∈ Icc (-2:ℝ) 2 ∧ Real.cos a < Real.cos (s*x)} ≤
      ENNReal.ofReal (8*a) := by
  let m := ⌊s⌋
  let I : Finset ℤ := Finset.Icc (-m) m
  let B (k : ℤ) := Ioo (((k:ℝ)*(2*Real.pi)-a)/s) (((k:ℝ)*(2*Real.pi)+a)/s)
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hsub : {x : ℝ | x ∈ Icc (-2:ℝ) 2 ∧ Real.cos a < Real.cos (s*x)} ⊆
      ⋃ k ∈ I, B k := by
    intro x hx
    obtain ⟨k,hk⟩ := price_cosine_superlevel_near_period ha.le hx.2
    have hπ : 3 < Real.pi := Real.pi_gt_three
    have hx₂ : |x| ≤ 2 := abs_le.mpr hx.1
    have hsk : |(k:ℝ)*(2*Real.pi)| < 2*s+a := by
      have he : (k:ℝ)*(2*Real.pi) = s*x- (s*x-(k:ℝ)*(2*Real.pi)) := by ring
      rw [he]
      have hT := abs_sub (s*x) (s*x-(k:ℝ)*(2*Real.pi))
      rw [abs_mul,abs_of_pos hs₀] at hT
      nlinarith only [hT,hk,mul_le_mul_of_nonneg_left hx₂ hs₀.le]
    have hkB : |(k:ℝ)| ≤ s := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)] at hsk
      by_contra! hh
      have hπ' := mul_le_mul_of_nonneg_left (show (6:ℝ) ≤ 2*Real.pi by linarith only [hπ]) (abs_nonneg (k:ℝ))
      nlinarith only [hsk,hπ',hh,ha₁,hs]
    have hm : k ∈ I := by
      have hK : -(m:ℝ) ≤ k ∧ (k:ℝ) ≤ m := by
        have hK' : k ≤ m := Int.le_floor.mpr (abs_le.mp hkB).2
        have hKm : -k ≤ m := Int.le_floor.mpr (by
          push_cast
          linarith only [(abs_le.mp hkB).1])
        exact ⟨by exact_mod_cast (neg_le.mp hKm),by exact_mod_cast hK'⟩
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hK.1,by exact_mod_cast hK.2⟩
    refine Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hm,?_⟩⟩
    change ((k:ℝ)*(2*Real.pi)-a)/s < x ∧ x < ((k:ℝ)*(2*Real.pi)+a)/s
    rw [div_lt_iff₀ hs₀,lt_div_iff₀ hs₀]
    exact ⟨by linarith only [(abs_lt.mp hk).1,mul_comm s x],
      by linarith only [(abs_lt.mp hk).2,mul_comm s x]⟩
  have hm : (0:ℤ) ≤ m := Int.floor_nonneg.mpr hs₀.le
  have hI : (I.card:ℝ) ≤ 3*s := by
    have hcard : (I.card:ℤ) = m+1-(-m) :=
      Int.card_Icc_of_le (-m) m (by omega : -m ≤ m+1)
    have hr : (I.card:ℝ) = (m:ℝ)+1-(-(m:ℝ)) := by exact_mod_cast hcard
    rw [hr]
    have ht : (m:ℝ) ≤ s := Int.floor_le s
    linarith only [ht,hs]
  have hB (k : ℤ) : (volume : Measure ℝ) (B k) = ENNReal.ofReal (2*a/s) := by
    rw [show B k = Ioo (((k:ℝ)*(2*Real.pi)-a)/s) (((k:ℝ)*(2*Real.pi)+a)/s) from rfl,
      Real.volume_Ioo]
    congr 1
    ring
  apply ((measure_mono hsub).trans (measure_biUnion_finset_le I B)).trans
  simp_rw [hB]
  rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_right hI (by positivity : 0 ≤ 2*a/s)
  have he : 3*s*(2*a/s) = 6*a := by field_simp; ring
  exact h.trans (he.symm ▸ (by linarith only [ha] : 6*a ≤ 8*a))

end Diffuse
