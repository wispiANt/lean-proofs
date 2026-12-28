module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Slice
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import Joined.Last.Avg
public import Joined.LastTools.Moments

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

private theorem central_gap {J : ℕ} {T U : ℤ}
    (hT : -(J : ℤ) ≤ T ∧ T ≤ J) (hU : -(J : ℤ) ≤ U ∧ U ≤ J)
    (changeAt : ℤ → Prop)
    (changed : ∀ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ¬ (j ≤ T ↔ j ≤ U) → changeAt j) :
    ((T : ℝ) - U) ^ 2 ≤ (2 * (J : ℝ)) *
      ∑ j ∈ Ioc (-(J : ℤ)) (J : ℤ), if changeAt j then 1 else 0 := by
  let s := Ioc (-(J : ℤ)) (J : ℤ)
  let e (j : ℤ) := (if j ≤ T then (1 : ℝ) else 0) - if j ≤ U then 1 else 0
  have count (w : ℤ) (hw : -(J : ℤ) ≤ w ∧ w ≤ J) :
      (∑ j ∈ s, if j ≤ w then (1 : ℝ) else 0) = (w : ℝ) + J := by
    rw [← sum_filter]
    have eq : s.filter (· ≤ w) = Ioc (-(J : ℤ)) w := by
      ext j
      simp only [s, mem_filter, mem_Ioc]
      omega
    rw [eq, sum_const, nsmul_eq_mul, mul_one, Int.card_Ioc]
    have h : 0 ≤ w - -(J : ℤ) := by omega
    have cast := Int.toNat_of_nonneg h
    rw [← Int.cast_natCast, cast, Int.cast_sub, Int.cast_neg, Int.cast_natCast, sub_neg_eq_add]
  have eSum : (∑ j ∈ s, e j) = (T : ℝ) - U := by
    simp only [e, sum_sub_distrib, count T hT, count U hU]
    ring
  have boundT : |(T : ℝ)| ≤ J := by
    apply abs_le.mpr
    exact_mod_cast hT
  have boundU : |(U : ℝ)| ≤ J := by
    apply abs_le.mpr
    exact_mod_cast hU
  have bound : |(T : ℝ) - U| ≤ 2 * J := (abs_sub _ _).trans (by linarith only [boundT, boundU])
  have localBound : |(T : ℝ) - U| ≤ ∑ j ∈ s, if changeAt j then (1 : ℝ) else 0 := by
    rw [← eSum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    by_cases h : changeAt j
    · dsimp [e]
      rw [ite_eq_left h]
      split_ifs <;> norm_num
    · have e' : j ≤ T ↔ j ≤ U := by
        by_contra hh
        exact h (changed j hj hh)
      simp [e, e', h]
  rw [← sq_abs, sq]
  exact mul_le_mul bound localBound (abs_nonneg _) (by positivity)

set_option maxHeartbeats 1000000 in
/-- A fixed central-window comparison costs its squared width times
the largest changed-layer probability. Fourth moments pay for both
exterior events, without a union bound on the central ranks. -/
theorem cutoff_l2_of_layer_change {n m J : ℕ} (hJ : 0 < J)
    (T U : Equiv.Perm (Fin n) → ℤ) (changeAt : Equiv.Perm (Fin n) → ℤ → Prop)
    (changed : ∀ σ ∈ sides n m, -(J : ℤ) ≤ T σ → T σ ≤ J →
      -(J : ℤ) ≤ U σ → U σ ≤ J → ∀ j ∈ Ioc (-(J : ℤ)) (J : ℤ),
        ¬ (j ≤ T σ ↔ j ≤ U σ) → changeAt σ j)
    {p M : ℝ} (hp : ∀ j ∈ Ioc (-(J : ℤ)) (J : ℤ),
      avg n m (fun σ => if changeAt σ j then 1 else 0) ≤ p)
    (hT : avg n m (fun σ => (T σ : ℝ) ^ 4) ≤ M)
    (hU : avg n m (fun σ => (U σ : ℝ) ^ 4) ≤ M) :
    avg n m (fun σ => ((T σ : ℝ) - U σ) ^ 2) ≤ 4 * (J : ℝ) ^ 2 * p + 8 * M / J ^ 2 := by
  let s := Ioc (-(J : ℤ)) (J : ℤ)
  have J0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have point (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ sides n m) :
      ((T σ : ℝ) - U σ) ^ 2 ≤
      (2 * (J : ℝ)) * (∑ j ∈ s, if changeAt σ j then 1 else 0) +
      4 * (T σ : ℝ) ^ 4 / J ^ 2 + 4 * (U σ : ℝ) ^ 4 / J ^ 2 := by
    have p0 : 0 ≤ (2 * (J : ℝ)) * ∑ j ∈ s, if changeAt σ j then (1 : ℝ) else 0 :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    let a := |(T σ : ℝ)|
    let b := |(U σ : ℝ)|
    have a0 : 0 ≤ a := abs_nonneg _
    have b0 : 0 ≤ b := abs_nonneg _
    have far {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) (hyJ : (J : ℝ) < y) :
        (x + y) ^ 2 ≤ 4 * y ^ 4 / J ^ 2 := by
      have h := pow_le_pow_left₀ (add_nonneg hx hy) (show x + y ≤ 2 * y by linarith) 2
      calc
        _ ≤ (2 * y) ^ 2 := h
        _ ≤ _ := by
          rw [le_div_iff₀ (by positivity), mul_pow]
          have hJ2 := pow_le_pow_left₀ J0.le hyJ.le 2
          nlinarith only [mul_le_mul_of_nonneg_left hJ2 (show 0 ≤ 2 ^ 2 * y ^ 2 by positivity)]
    by_cases hcentral : a ≤ (J : ℝ) ∧ b ≤ (J : ℝ)
    · have hT' : -(J : ℤ) ≤ T σ ∧ T σ ≤ J := by
        have e := abs_le.mp hcentral.1
        exact_mod_cast e
      have hU' : -(J : ℤ) ≤ U σ ∧ U σ ≤ J := by
        have e := abs_le.mp hcentral.2
        exact_mod_cast e
      have h := central_gap hT' hU' (changeAt σ) (changed σ hσ hT'.1 hT'.2 hU'.1 hU'.2)
      linarith only [h, (show 0 ≤ 4 * (T σ : ℝ) ^ 4 / J ^ 2 by positivity),
        (show 0 ≤ 4 * (U σ : ℝ) ^ 4 / J ^ 2 by positivity)]
    · have v : ((T σ : ℝ) - U σ) ^ 2 ≤ (a + b) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 2
      rcases le_total a b with hab | hba
      · have h := v.trans (far a0 b0 hab (by by_contra! h; exact hcentral ⟨hab.trans h, h⟩))
        have eq : b ^ 4 = (U σ : ℝ) ^ 4 := by dsimp [b]; exact (Even.pow_abs (by decide : Even 4) _)
        rw [eq] at h
        linarith only [h, p0, (show 0 ≤ 4 * (T σ : ℝ) ^ 4 / J ^ 2 by positivity)]
      · rw [add_comm a b] at v
        have h := v.trans (far b0 a0 hba (by by_contra! h; exact hcentral ⟨h, hba.trans h⟩))
        have eq : a ^ 4 = (T σ : ℝ) ^ 4 := by dsimp [a]; exact (Even.pow_abs (by decide : Even 4) _)
        rw [eq] at h
        linarith only [h, p0, (show 0 ≤ 4 * (U σ : ℝ) ^ 4 / J ^ 2 by positivity)]
  refine (avg_mono point).trans ?_
  rw [avg_add, avg_add, avg_mul, avg_sum]
  have factor (A : Equiv.Perm (Fin n) → ℤ) :
      avg n m (fun σ => 4 * (A σ : ℝ) ^ 4 / J ^ 2) =
        (((J : ℝ) ^ 2)⁻¹ * 4) * avg n m (fun σ => (A σ : ℝ) ^ 4) := by
    rw [← avg_mul]
    exact avg_congr fun σ _ => by ring
  rw [factor T, factor U]
  have hs : (∑ j ∈ s, avg n m (fun σ => if changeAt σ j then 1 else 0)) ≤ (2 * (J : ℝ)) * p := by
    refine (sum_le_sum hp).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
    rw [Int.card_Ioc]
    have e : ((J : ℤ) - -(J : ℤ)).toNat = 2 * J := by omega
    rw [e]
    norm_num
  have hv := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * (J : ℝ) by positivity)
  have hT' := mul_le_mul_of_nonneg_left hT (show 0 ≤ ((J : ℝ) ^ 2)⁻¹ * 4 by positivity)
  have hU' := mul_le_mul_of_nonneg_left hU (show 0 ≤ ((J : ℝ) ^ 2)⁻¹ * 4 by positivity)
  simp only [div_eq_mul_inv]
  linarith only [hv, hT', hU']

end Last
