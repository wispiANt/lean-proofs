module

public import Joined.Last.LevelsE

@[expose] public section

universe u v w

open Finset Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowSlices

variable {α : Type u} [decAlpha : DecidableEq α] {I : Finset α} {A B : ℕ}

/-- Paper 2.9 in L². The estimate is uniform even on the original sparse slice. -/
theorem overlap_operator_two (hA : 0 < A) (hB : 0 < B)
    (hsize : (A : ℝ) + B ≤ (4 / 5 : ℝ) * I.card)
    (hcomp₁ : (A : ℝ) ≤ 6 * B) (hcomp₂ : (B : ℝ) ≤ 6 * A)
    (g : Finset α → ℝ) :
    ms I A (fun X => one I B g X - dis I B g X) ≤ (200 / ((A : ℝ) + B)) ^ 2 * ms I B g := by
  have A0 : (0 : ℝ) < A := by exact_mod_cast hA
  have B0 : (0 : ℝ) < B := by exact_mod_cast hB
  have M0 : (0 : ℝ) < I.card := by linarith
  have hAB : A + B < I.card := by
    have : ((A + B : ℕ) : ℝ) < I.card := by push_cast; linarith
    exact_mod_cast this
  have B0' := hB
  have cB : ((I.card - B : ℕ) : ℝ) = I.card - B := Nat.cast_sub (by omega)
  have mB : 0 < (I.card : ℝ) - B := by linarith
  have h0 : ∀ X ∈ powersetCard A I, (one I B g X - dis I B g X) ^ 2 = ((I.card - B) / A) ^ 2 * dis I B (exc I g - g) X ^ 2 := fun X hX => by
    rw [map_sub, Pi.sub_apply, dis_exc B0' hAB hX, cB]; field_simp; ring
  have e1 : ms I A (fun X => one I B g X - dis I B g X) = ((I.card - B) / A) ^ 2 * ms I A (dis I B (exc I g - g)) := by
    simp only [ms_apply]; rw [expect_congr rfl h0, ← mul_expect]
  have e2 : ∀ j, pr I B j (res I B (exc I g - g)) = (-(j * (I.card - j + 1) / (B * (I.card - B))) : ℝ) • pr I B j (res I B g) := fun j => by
    rw [map_sub, map_sub, ← Ex_res]
    set x := res I B g
    have : pr I B j (Ex I B x) = (1 - j * (I.card - j + 1) / (B * (I.card - B)) : ℝ) • pr I B j x := by
      by_cases hj : j ∈ range (B + 1)
      · conv_lhs => rw [← pr_sum x, map_sum, map_sum]
        rw [sum_eq_single j]
        · rw [Ex_scalar B0' (by omega) (pr_mem x), map_smul, pr_of_mem (pr_mem x), ite_eq_left rfl]
        · intro i _ hi
          rw [Ex_scalar B0' (by omega) (pr_mem x), map_smul, pr_of_mem (pr_mem x), ite_eq_right hi, smul_zero]
        · intro h; exact absurd hj h
      · have z : ∀ y : E I B, pr I B j y = 0 := fun y => by
          conv_lhs => rw [← pr_sum y, map_sum]
          refine sum_eq_zero fun i hi => ?_
          rw [pr_of_mem (pr_mem y), ite_eq_right (ne_of_mem_of_not_mem hi hj)]
        rw [z, z, smul_zero]
    rw [this, sub_smul, one_smul, neg_smul]; abel
  rw [e1, ms_dis (by omega), ms_split g, ← mul_div_assoc, ← mul_div_assoc, mul_sum, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j hj => ?_) (by positivity)
  rw [e2, norm_smul, mul_pow, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have jB : j ≤ B := by have := mem_range.mp hj; omega
  have jM : (j : ℝ) ≤ I.card := by exact_mod_cast (by omega : j ≤ I.card)
  have j0 : (0 : ℝ) ≤ j := by positivity

  have mA : 0 < (I.card : ℝ) - A := by linarith
  let q := ((A : ℝ) / (I.card - B)) * ((B : ℝ) / (I.card - A))
  have q0 : 0 ≤ q := by unfold q; positivity
  have hA' : ((A : ℝ) / (I.card - B)) ≤ 4 / 5 := by
    rw [div_le_iff₀ mB]
    linarith
  have hB' : ((B : ℝ) / (I.card - A)) ≤ 4 / 5 := by
    rw [div_le_iff₀ mA]
    linarith
  have hq : q ≤ (4 / 5 : ℝ) ^ 2 := by
    unfold q
    rw [sq]
    exact mul_le_mul hA' hB' (by positivity) (by norm_num)
  have qmult : q * (I.card : ℝ) ^ 2 ≤ 25 * ((A : ℝ) * B) := by
    unfold q
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (mul_pos mB mA)]
    have hl : (I.card : ℝ) / 5 ≤ (I.card : ℝ) - B := by linarith
    have hr : (I.card : ℝ) / 5 ≤ (I.card : ℝ) - A := by linarith
    have hlow := mul_le_mul hl hr (by positivity) mB.le
    have hp := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 25 * ((A : ℝ) * B) by positivity)
    nlinarith only [hp]
  have hmult : tsq B A I.card j ≤ q ^ j := by
    unfold tsq q
    rw [mul_pow]
    have r1 := cf_le (A := A) (B := B) (j := j) (M := I.card) (by omega) (by omega)
    have r2 := cf_le (A := B) (B := A) (j := j) (M := I.card) (by omega) (by omega)
    rw [Nat.cast_sub (by omega : B ≤ I.card)] at r2
    rw [Nat.cast_sub (by omega : A ≤ I.card)] at r1
    exact mul_le_mul r2 r1 (cf_nonneg _ _ _ _) (by positivity)
  have hpos : 0 ≤ (j : ℝ) * (I.card - j + 1) / (B * (I.card - B)) := by
    have : 0 ≤ (I.card : ℝ) - j + 1 := by linarith
    positivity
  rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hpos]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp; positivity
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  let J : ℝ := j * I.card / ((A : ℝ) * B)
  have hJ : (j : ℝ) * (I.card - j + 1) / ((A : ℝ) * B) ≤ J := by
    unfold J
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) j0
  have hJ0 : 0 ≤ (j : ℝ) * (I.card - j + 1) / ((A : ℝ) * B) := by
    have : 0 ≤ (I.card : ℝ) - j + 1 := by linarith
    positivity
  have hjq : (j : ℝ) ^ 2 * q ^ (j - 1) ≤ 36 := by
    have ht := mul_pow_le (q := 4 / 5) (by norm_num) (by norm_num) (j - 1)
    have hpow : (4 / 5 : ℝ) ^ (j - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj0, Nat.cast_one]
    rw [hcast] at ht
    have hjp : (j : ℝ) * (4 / 5 : ℝ) ^ (j - 1) ≤ 6 := by
      norm_num at ht
      nlinarith only [ht,hpow]
    calc
      _ ≤ (j : ℝ) ^ 2 * ((4 / 5 : ℝ) ^ 2) ^ (j - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0 hq _) (sq_nonneg _)
      _ = ((j : ℝ) * (4 / 5 : ℝ) ^ (j - 1)) ^ 2 := by rw [← pow_mul, Nat.mul_comm 2, pow_mul, mul_pow]
      _ ≤ _ := by
        convert pow_le_pow_left₀ (by positivity : 0 ≤ (j : ℝ) * (4 / 5 : ℝ) ^ (j - 1)) hjp 2 using 1
        norm_num
  calc
    _ = tsq B A I.card j * ((j : ℝ) * (I.card - j + 1) / (A * B)) ^ 2 := by
      field_simp
    _ ≤ q ^ j * J ^ 2 := by
      exact mul_le_mul hmult (pow_le_pow_left₀ hJ0 hJ _) (by positivity) (by positivity)
    _ = ((j : ℝ) ^ 2 * q ^ (j - 1)) * (q * (I.card : ℝ) ^ 2 / ((A : ℝ) * B) ^ 2) := by
      nth_rw 1 [show j = (j - 1) + 1 by omega, pow_succ]
      unfold J
      ring
    _ ≤ 36 * (25 / ((A : ℝ) * B)) := by
      apply mul_le_mul hjq _ (by positivity) (by norm_num)
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_right qmult (by positivity : 0 ≤ ((A : ℝ) * B))]
    _ ≤ _ := by
      have hsq : ((A : ℝ) + B) ^ 2 ≤ 14 * ((A : ℝ) * B) := by
        nlinarith [mul_le_mul_of_nonneg_left hcomp₁ A0.le, mul_le_mul_of_nonneg_left hcomp₂ B0.le]
      rw [← mul_div_assoc, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hsq, (mul_pos A0 B0)]

end WindowSlices
