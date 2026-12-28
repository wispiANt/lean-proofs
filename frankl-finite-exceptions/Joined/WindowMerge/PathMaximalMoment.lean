module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators Interval
open MeasureTheory Set

namespace WindowMerge

noncomputable section

private theorem power_cut_integrable (k : ℕ) {x B : ℝ} (hB : 0 ≤ B) :
    IntervalIntegrable (fun t : ℝ => (Iic x).indicator (fun s => s^k) t) volume 0 B := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB]
  exact (((continuous_id.pow k).intervalIntegrable 0 B).1).indicator measurableSet_Iic

private theorem power_cut_integral (k : ℕ) {x B : ℝ} (hx : 0 ≤ x) (hB : x ≤ B) :
    (∫ t in (0 : ℝ)..B, (Iic x).indicator (fun s => s^k) t) =
      x^(k+1)/((k : ℝ)+1) := by
  calc
    _ = ∫ t in (0 : ℝ)..x, t^k :=
      intervalIntegral.integral_indicator (μ := volume) (f := fun s : ℝ => s^k) ⟨hx,hB⟩
    _ = _ := by simp [integral_pow, Nat.cast_add]

private theorem eighth_young (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y^7 ≤ 16*x^8+(7/16)*y^8 := by
  have h : 0 ≤ (2*x-y)^2 *
      ((2*x)^6+2*(2*x)^5*y+3*(2*x)^4*y^2+4*(2*x)^3*y^3+
        5*(2*x)^2*y^4+6*(2*x)*y^5+7*y^6) := by positivity
  nlinarith only [h]

/-- The finite weighted form of Doob's eighth-moment inequality used in
§12.4(c). The input is the first-crossing expectation inequality. -/
theorem finite_maximal_eighth {Ω : Type*} [Fintype Ω]
    (w M T : Ω → ℝ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ x, 0 ≤ w x)
    (hM : ∀ x, 0 ≤ M x ∧ M x ≤ B) (hT : ∀ x, 0 ≤ T x)
    (hcross : ∀ t ∈ Ioc (0 : ℝ) B,
      t*(∑ x, if t ≤ M x then w x else 0) ≤
        ∑ x, if t ≤ M x then w x*T x else 0) :
    (∑ x, w x*(M x)^8) ≤ 64*(∑ x, w x*(T x)^8) := by
  classical
  let L (x : Ω) (t : ℝ) := w x * (Iic (M x)).indicator (fun s => s^7) t
  let R (x : Ω) (t : ℝ) := (w x*T x) * (Iic (M x)).indicator (fun s => s^6) t
  have hL (x : Ω) : IntervalIntegrable (L x) volume 0 B :=
    (power_cut_integrable 7 hB).const_mul _
  have hR (x : Ω) : IntervalIntegrable (R x) volume 0 B :=
    (power_cut_integrable 6 hB).const_mul _
  have hp (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) B) :
      (∑ x, L x t) ≤ ∑ x, R x t := by
    have he := mul_le_mul_of_nonneg_right (hcross t ht) (pow_nonneg ht.1.le 6)
    simp only [L, R, Set.indicator_apply, Set.mem_Iic]
    simp only [Finset.sum_mul, Finset.mul_sum] at he
    convert he using 1 <;> apply Finset.sum_congr rfl <;> intro x _ <;>
      split_ifs <;> ring
  have h := intervalIntegral.integral_mono_on hB
    (IntervalIntegrable.sum Finset.univ (fun x _ => hL x))
    (IntervalIntegrable.sum Finset.univ (fun x _ => hR x))
    (fun t ht => by
      simp only [Finset.sum_apply]
      rcases ht.1.lt_or_eq with hh | hh
      · exact hp t ⟨hh, ht.2⟩
      · rw [← hh]
        simp [L,R,Set.indicator_apply])
  · simp only [Finset.sum_apply] at h
    rw [intervalIntegral.integral_finsetSum (fun x _ => hL x),
      intervalIntegral.integral_finsetSum (fun x _ => hR x)] at h
    have hLi (x : Ω) :
        (∫ t in (0 : ℝ)..B, L x t) = w x*(M x)^8/8 := by
      unfold L
      rw [intervalIntegral.integral_const_mul, power_cut_integral 7 (hM x).1 (hM x).2]
      norm_num
      ring
    have hRi (x : Ω) :
        (∫ t in (0 : ℝ)..B, R x t) = (w x*T x)*(M x)^7/7 := by
      unfold R
      rw [intervalIntegral.integral_const_mul, power_cut_integral 6 (hM x).1 (hM x).2]
      norm_num
      ring
    simp only [hLi, hRi, ← Finset.sum_div] at h
    have hYoung : (∑ x, (w x*T x)*(M x)^7) ≤
        16*(∑ x, w x*(T x)^8)+(7/16)*(∑ x, w x*(M x)^8) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have hv := mul_le_mul_of_nonneg_left (eighth_young (T x) (M x) (hT x) (hM x).1) (hw x)
      linarith only [hv]
    have ht0 : 0 ≤ ∑ x, w x*(T x)^8 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (pow_nonneg (hT x) _)
    linarith only [h,hYoung,ht0]

end
end WindowMerge
