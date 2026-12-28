module

public import Joined.MergerRankWeights
public import Joined.MergerWeightedHolder
public import Joined.WeightedSurvivalMoment

@[expose] public section

open Finset

namespace WindowRanks

/-- Bound both occurrence sums in a first-difference moment term,
using the clipped width and the centered moment on the same law. -/
theorem merger_rank_survival_factors {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X : Ω → ℤ) (lo hi : ℤ) (μ u p q : ℝ)
    (hlo : (lo : ℝ) ≤ μ) (hhi : μ ≤ (hi : ℝ))
    (hu : 1 ≤ u) (hUp : u < p) (hpq : p.HolderConjugate q)
    (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1) :
    let S := Icc lo hi
    let A := cutoffSurvivalVariance w X
    let W (i : ℤ) := (1+|(i : ℝ)-μ|)^(u-1)
    let B := 2*3^(u-1) * (∑ x, w x * |(X x : ℝ)-μ|^u)
    let v := (u-1)*(q/p)
    (∑ i ∈ S, W i * (A i)^(1/q)) ≤ B^(1/q) * ((1+(hi : ℝ)-lo)^u)^(1/p) ∧
    (∑ i ∈ S, (A i)^(1/p)) ≤ B^(1/p) * (2*(2+(hi : ℝ)-lo)^(1-v)/(1-v))^(1/q) := by
  intro S A W B v
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hA (i : ℤ) : 0 ≤ A i := by
    let t := ∑ x, if i ≤ X x then w x else 0
    have h₀ : 0 ≤ t := sum_nonneg fun x _ => by split_ifs <;> simp [hw x]
    have h₁ : t ≤ 1 := by
      rw [← hw₁]
      apply sum_le_sum
      intro x _
      split_ifs <;> simp [hw x]
    exact mul_nonneg h₀ (sub_nonneg.mpr h₁)
  have hW (i : ℤ) : 0 < W i := by
    unfold W
    exact Real.rpow_pos_of_pos (by positivity) _
  have hS : 0 ≤ ∑ i ∈ S, W i * A i :=
    sum_nonneg fun i _ => mul_nonneg (hW i).le (hA i)
  have hv₀ : 0 ≤ v := by
    unfold v
    exact mul_nonneg (sub_nonneg.mpr hu) (div_nonneg hpq.symm.pos.le hpq.pos.le)
  have hv₁ : v < 1 := by
    have H : (p-1)*(q/p) = 1 := by
      rw [← mul_div_assoc,hpq.sub_one_mul_conj,div_self hpq.pos.ne']
    exact (mul_lt_mul_of_pos_right (sub_lt_sub_right hUp 1)
      (div_pos hpq.symm.pos hpq.pos)).trans_eq H
  have hM : (∑ i ∈ S, W i * A i) ≤ B :=
    integer_weighted_survival_moment w X μ u lo hi hu hw hw₁
  have hPlus : (∑ i ∈ S, W i) ≤ (1+(hi : ℝ)-lo)^u :=
    merger_positive_weight_sum lo hi μ u hlo hhi hu
  have hMinus : (∑ i ∈ S, (W i)^(-(q/p))) ≤ 2*(2+(hi : ℝ)-lo)^(1-v)/(1-v) := by
    have hEq (i : ℤ) : (W i)^(-(q/p)) = (1+|(i : ℝ)-μ|)^(-v) := by
      unfold v W
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      ring
    simp_rw [hEq]
    exact merger_inverse_weight_sum lo hi μ v hlo hhi hv₀ hv₁
  obtain ⟨hFirst,hSecond⟩ := merger_weighted_survival_holder S W A p q hpq
    (fun i _ => hW i) (fun i _ => hA i)
  exact ⟨hFirst.trans (mul_le_mul (Real.rpow_le_rpow hS hM (by positivity))
      (Real.rpow_le_rpow (sum_nonneg fun i _ => (hW i).le) hPlus (by positivity))
      (Real.rpow_nonneg (sum_nonneg fun i _ => (hW i).le) _) (Real.rpow_nonneg (hS.trans hM) _)),
    hSecond.trans (mul_le_mul (Real.rpow_le_rpow hS hM (by positivity))
      (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hW i).le _) hMinus (by positivity))
      (Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hW i).le _) _)
      (Real.rpow_nonneg (hS.trans hM) _))⟩

end WindowRanks
