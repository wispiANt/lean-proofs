module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Joined.WindowMerge.PoolSquareBound
public import Joined.WindowMerge.ResetCountTail

@[expose] public section

/-! A Poisson count of mean `2l`, each point kept with probability one half, is a Poisson count of
mean `l`. Resetting large counts to zero changes a bounded mean by `4e^{-l/4}`. -/

open Finset WindowMerge
open scoped BigOperators

namespace GainNodes
noncomputable section

theorem poisson_nonneg {l : ℝ} (hl : 0 ≤ l) (n : ℕ) : 0 ≤ poissonMass l n := by
  unfold poissonMass; positivity

theorem poisson_sum (l : ℝ) : HasSum (fun n => poissonMass l n) 1 := by
  have h := poisson_centered_exp_hasSum l 0
  simpa using h

/-- The mean over the reset count against the mean over the Poisson count. -/
theorem reset_mean {l : ℝ} (hl : 0 < l) {F : ℕ → ℝ} (hF : ∀ n, |F n| ≤ 1) :
    |(∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n*F n.val)-∑' n, poissonMass l n*F n| ≤
      4*Real.exp (-l/4) := by
  have hp := poisson_nonneg hl.le
  have hs := (poisson_sum l).summable
  have s₁ : Summable fun n => poissonMass l n*F (if (n:ℝ) ≤ 2*l then n else 0) :=
    Summable.of_norm_bounded hs fun n => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp n)]
      exact mul_le_of_le_one_right (hp n) (hF _)
  have s₂ : Summable fun n => poissonMass l n*F n := Summable.of_norm_bounded hs fun n => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp n)]
      exact mul_le_of_le_one_right (hp n) (hF _)
  have ht := reset_poisson_count_tail l l hl hl.le
  set T : ℕ → ℝ := fun n => if l ≤ |(if (n:ℝ) ≤ 2*l then (n:ℝ) else 0)-l| then poissonMass l n else 0
    with hT
  have s₃ : Summable T := Summable.of_norm_bounded hs fun n => by
    simp only [hT]; split_ifs <;> simp [abs_of_nonneg (hp n),hp n]
  rw [reset_count_test_tsum l hl.le F,← s₁.tsum_sub s₂]
  have key (n : ℕ) : ‖poissonMass l n*F (if (n:ℝ) ≤ 2*l then n else 0)-poissonMass l n*F n‖ ≤
      2*T n := by
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp n)]
    by_cases hn : (n:ℝ) ≤ 2*l
    · have : 0 ≤ T n := by simp only [hT]; split_ifs <;> first | exact hp n | exact le_rfl
      simp only [ite_eq_left hn,sub_self,abs_zero,mul_zero]; linarith
    · have : T n = poissonMass l n := by
        simp only [hT,ite_eq_right hn,zero_sub,abs_neg,abs_of_pos hl,le_refl,ite_true]
      rw [this,mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hp n)
      have h₁ := hF n
      have h₂ := hF (if (n:ℝ) ≤ 2*l then n else 0)
      exact (abs_sub _ _).trans (by linarith)
  have h := tsum_of_norm_bounded (s₃.mul_left 2).hasSum key
  rw [Real.norm_eq_abs,tsum_mul_left] at h
  have e : -l^2/(4*l) = -l/4 := by field_simp
  rw [e] at ht
  linarith

theorem poisson_thin {l : ℝ} (hl : 0 ≤ l) {q : ℕ → ℝ} (hq : ∀ n, |q n| ≤ 1) :
    ∑' n, poissonMass (l+l) n*∑ m ∈ range (n+1), (n.choose m:ℝ)*(1/2)^n*q m =
      ∑' m, poissonMass l m*q m := by
  have hp := poisson_nonneg hl
  have hs := (poisson_sum l).summable
  have s₁ : Summable fun n => ‖poissonMass l n*q n‖ := Summable.of_nonneg_of_le
    (fun n => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp n)]
      exact mul_le_of_le_one_right (hp n) (hq _)) hs
  have s₂ : Summable fun n => ‖poissonMass l n‖ := hs.norm
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm s₁ s₂
  rw [(poisson_sum l).tsum_eq,mul_one] at h
  rw [h]
  refine tsum_congr fun n => ?_
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm'
  simp only [Nat.add_sub_cancel_left]
  have hc : (((m+j).choose m:ℕ):ℝ) = (m+j).factorial/(m.factorial*j.factorial) := by
    rw [Nat.cast_add_choose]
  have h₁ : ((m+j).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h₂ : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h₃ : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h₄ : (l+l)^(m+j)*(1/2)^(m+j) = l^m*l^j := by rw [← mul_pow,← pow_add]; congr 1; ring
  have h₅ : Real.exp (-(l+l)) = Real.exp (-l)*Real.exp (-l) := by rw [← Real.exp_add]; congr 1; ring
  unfold poissonMass
  rw [hc,h₅]
  field_simp
  linear_combination (q m)*h₄

/-- **The counts of the two experiments.** -/
theorem reset_thin {l : ℝ} (hl : 0 < l) {P q : ℕ → ℝ} (hq : ∀ n, |q n| ≤ 1)
    (hP : ∀ n ≤ ⌊(l+l)+(l+l)⌋₊, P n = ∑ m ∈ range (n+1), (n.choose m:ℝ)*(1/2)^n*q m) :
    |(∑ n : Fin (⌊(l+l)+(l+l)⌋₊+1), resetCountMass (l+l) n*P n.val)-
      ∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n*q n.val| ≤ 8*Real.exp (-l/4) := by
  let P' (n : ℕ) : ℝ := ∑ m ∈ range (n+1), (n.choose m:ℝ)*(1/2)^n*q m
  have hP' (n : ℕ) : |P' n| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ m ∈ range (n+1), (n.choose m:ℝ)*(1/2)^n := sum_le_sum fun m _ => by
          rw [abs_mul,abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (hq m)
      _ = 1 := by
          rw [← sum_mul]
          have : ∑ m ∈ range (n+1), (n.choose m:ℝ) = 2^n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [this,← mul_pow]; norm_num
  have h₁ := reset_mean (show 0 < l+l by linarith) hP'
  have h₂ := reset_mean hl hq
  have h₃ : ∑ n : Fin (⌊(l+l)+(l+l)⌋₊+1), resetCountMass (l+l) n*P n.val =
      ∑ n : Fin (⌊(l+l)+(l+l)⌋₊+1), resetCountMass (l+l) n*P' n.val :=
    sum_congr rfl fun n _ => by rw [hP n.val (Nat.lt_succ_iff.mp n.isLt)]
  have h₄ : ∑' n, poissonMass (l+l) n*P' n = ∑' m, poissonMass l m*q m := poisson_thin hl.le hq
  rw [h₃]
  rw [h₄] at h₁
  have h₅ : Real.exp (-(l+l)/4) ≤ Real.exp (-l/4) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

end
end GainNodes
