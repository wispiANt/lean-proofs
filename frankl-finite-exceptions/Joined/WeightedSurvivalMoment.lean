module

public import Joined.IntegerSurvivalNorm

@[expose] public section

open Finset

namespace WindowRanks

set_option maxHeartbeats 650000 in
private theorem integer_crossing_weight (x lo hi : ℤ) (μ u : ℝ) (hu : 1 ≤ u) :
    let m := round μ
    let S := (Icc lo hi).filter fun i => min x m < i ∧ i ≤ max x m
    (∑ i ∈ S, (1 + |(i : ℝ) - μ|)^(u-1)) ≤ 2 * 3^(u-1) * |(x : ℝ)-μ|^u := by
  classical
  intro m S
  by_cases hx : x = m
  · have hS : S = ∅ := by
      ext i
      simp [S,hx]
    rw [hS,sum_empty]
    positivity
  let d := |(x : ℝ)-μ|
  have hμ : |(m : ℝ)-μ| ≤ 1/2 := by
    rw [abs_sub_comm (m : ℝ) μ]
    exact abs_sub_round μ
  have hΔ : (1 : ℝ) ≤ |(x : ℝ) - (m : ℝ)| := by
    rcases lt_or_gt_of_ne hx with H | H
    · have hle : (x : ℝ) ≤ (m : ℝ) := by exact_mod_cast H.le
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      have h : (x : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show x+1 ≤ m by omega)
      linarith only [h]
    · have hle : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast H.le
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have h : (m : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast (show m+1 ≤ x by omega)
      linarith only [h]
  have hd : 1/2 ≤ d := by
    have H := abs_sub_le (x : ℝ) μ (m : ℝ)
    rw [abs_sub_comm μ] at H
    linarith only [hΔ,hμ,H]
  have hCard : (S.card : ℝ) ≤ 2*d := by
    have H : S ⊆ Ioc (min x m) (max x m) := fun i hi => mem_Ioc.mpr (mem_filter.mp hi).2
    have H' := card_le_card H
    rw [Int.card_Ioc] at H'
    have hCast : (((max x m - min x m).toNat : ℕ) : ℝ) =
        |(x : ℝ) - (m : ℝ)| := by
      have hh : ((max x m - min x m).toNat : ℤ) = max x m - min x m :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_max))
      rcases le_total x m with h | h
      · rw [max_eq_right h,min_eq_left h] at hh
        have hc : (x : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
        rw [abs_of_nonpos (sub_nonpos.mpr hc),neg_sub,max_eq_right h,min_eq_left h]
        exact_mod_cast hh
      · rw [max_eq_left h,min_eq_right h] at hh
        have hc : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
        rw [abs_of_nonneg (sub_nonneg.mpr hc),max_eq_left h,min_eq_right h]
        exact_mod_cast hh
    have H'' : (S.card : ℝ) ≤ (((max x m - min x m).toNat : ℕ) : ℝ) := by exact_mod_cast H'
    rw [hCast] at H''
    have ht := abs_sub_le (x : ℝ) μ (m : ℝ)
    rw [abs_sub_comm μ] at ht
    linarith only [hd,hμ,ht,H'']
  have hPoint (i : ℤ) (hi : i ∈ S) : 1 + |(i : ℝ)-μ| ≤ 3*d := by
    have hInt := (mem_filter.mp hi).2
    have hLo : min (x : ℝ) (m : ℝ) ≤ (i : ℝ) := by
      exact_mod_cast hInt.1.le
    have hHi : (i : ℝ) ≤ max (x : ℝ) (m : ℝ) := by
      exact_mod_cast hInt.2
    have hA := abs_le.mp (show |(x : ℝ)-μ| ≤ d from le_rfl)
    have hB := abs_le.mp (hμ.trans hd)
    have hXlo : μ-d ≤ (x : ℝ) := by linarith only [hA.1]
    have hMlo : μ-d ≤ (m : ℝ) := by linarith only [hB.1]
    have hXhi : (x : ℝ) ≤ μ+d := by linarith only [hA.2]
    have hMhi : (m : ℝ) ≤ μ+d := by linarith only [hB.2]
    have hL := (le_min hXlo hMlo).trans hLo
    have hU := hHi.trans (max_le hXhi hMhi)
    have H : |(i : ℝ)-μ| ≤ d := abs_le.mpr
      ⟨by linarith only [hL],by linarith only [hU]⟩
    linarith only [hd,H]
  calc
    _ ≤ ∑ _ ∈ S, (3*d)^(u-1) := sum_le_sum fun i hi =>
      Real.rpow_le_rpow (by positivity) (hPoint i hi) (sub_nonneg.mpr hu)
    _ ≤ (2*d) * (3*d)^(u-1) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by
      have hd₀ : 0 < d := by linarith
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hd₀.le]
      calc
        _ = (2 * 3^(u-1)) * (d * d^(u-1)) := by ring
        _ = (2 * 3^(u-1)) * (d^(1 : ℝ) * d^(u-1)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hd₀, show 1+(u-1)=u by ring]

/-- The weighted integer survival sum in the discrete §14.1
calculation, with no additive term at subunit scales. -/
theorem integer_weighted_survival_moment {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (X : Ω → ℤ) (μ u : ℝ) (lo hi : ℤ) (hu : 1 ≤ u)
    (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1) :
    (∑ i ∈ Icc lo hi, (1+|(i : ℝ)-μ|)^(u-1) * cutoffSurvivalVariance w X i) ≤
      (2 * 3^(u-1)) * ∑ x, w x * |(X x : ℝ)-μ|^u := by
  classical
  let m := round μ
  let D i := (1+|(i : ℝ)-μ|)^(u-1)
  let R (x : Ω) (i : ℤ) := min (X x) m < i ∧ i ≤ max (X x) m
  have hp (i : ℤ) :
      cutoffSurvivalVariance w X i ≤ ∑ x, if R x i then w x else 0 := by
    let p := ∑ x, if i ≤ X x then w x else 0
    let q := ∑ x, if X x < i then w x else 0
    have h₀ : 0 ≤ p := sum_nonneg fun x _ => by split_ifs <;> simp [hw]
    have hq₀ : 0 ≤ q := sum_nonneg fun x _ => by split_ifs <;> simp [hw]
    have hTotal : p+q = 1 := by
      dsimp [p,q]
      rw [← sum_add_distrib, ← hw₁]
      apply sum_congr rfl
      intro x _
      by_cases H : i ≤ X x <;> simp [H,not_lt_of_ge,lt_of_not_ge]
    have h₁ : p ≤ 1 := by linarith
    have hq₁ : q ≤ 1 := by linarith
    change p*(1-p) ≤ _
    rw [show 1-p=q by linarith]
    by_cases hi : i ≤ m
    · have H (x : Ω) : R x i ↔ X x < i := by dsimp [R]; omega
      simp_rw [H]
      exact mul_le_of_le_one_left hq₀ h₁
    · have H (x : Ω) : R x i ↔ i ≤ X x := by dsimp [R]; omega
      simp_rw [H]
      exact mul_le_of_le_one_right h₀ hq₁
  calc
    _ ≤ ∑ i ∈ Icc lo hi, D i * ∑ x, if R x i then w x else 0 :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i) (by positivity : 0 ≤ D i)
    _ = ∑ x, w x * ∑ i ∈ (Icc lo hi).filter (R x), D i := by
      simp_rw [mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      split_ifs <;> ring
    _ ≤ ∑ x, w x * ((2*3^(u-1))*|(X x : ℝ)-μ|^u) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (integer_crossing_weight (X x) lo hi μ u hu) (hw x)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring

end WindowRanks
