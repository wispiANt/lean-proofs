module

public import Mathlib.Algebra.Order.Floor.Ring
public import Joined.ClippedCutoff
public import Joined.CutoffFieldTelescoping

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The square of a centered sum of passing probabilities is at most
the corresponding weighted tail sum. Filling ranks nearest zero first
gives this bound even if the probabilities are not nested. -/
theorem aggregate_square_tail_bound (lo hi : ℤ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (a : ℤ → ℝ) (ha : ∀ z ∈ Ioc lo hi, a z ∈ Set.Icc 0 1) :
    let B := ∑ z ∈ Ioc lo hi, (a z-(if z ≤ 0 then (1 : ℝ) else 0))
    B^2 ≤ ∑ z ∈ Ioc lo hi, (2*(z : ℝ)-1)*(a z-(if z ≤ 0 then 1 else 0)) := by
  classical
  intro B
  let J := Ioc lo hi
  let I (z : ℤ) : ℝ := if z ≤ 0 then 1 else 0
  let w (z : ℤ) := 2*(z : ℝ)-1
  have hShift (t : ℤ) (hL : lo ≤ t) (hH : t ≤ hi) :
      ∑ z ∈ J, ((if z ≤ t then (1 : ℝ) else 0)-I z) = (t : ℝ) := by
    have h0 := cutoff_as_survival_sum lo hi 0 hlo hhi
    rw [sum_sub_distrib]
    dsimp only [J,I]
    rw [cutoff_as_survival_sum lo hi t hL hH]
    push_cast at h0
    linarith only [h0]
  have hBL : (lo : ℝ) ≤ B := by
    rw [← hShift lo le_rfl (hlo.trans hhi)]
    exact sum_le_sum fun z hz => sub_le_sub_right
      (by rw [if_neg (not_le.mpr (mem_Ioc.mp hz).1)]; exact (ha z hz).1) _
  have hBH : B ≤ (hi : ℝ) := by
    rw [← hShift hi (hlo.trans hhi) le_rfl]
    exact sum_le_sum fun z hz => sub_le_sub_right
      (by rw [if_pos (mem_Ioc.mp hz).2]; exact (ha z hz).2) _
  let t : ℤ := ⌊B+1/2⌋
  have ht₁ : (t : ℝ) ≤ B+1/2 := Int.floor_le _
  have ht₂ : B+1/2 < (t : ℝ)+1 := Int.lt_floor_add_one _
  have htL : lo ≤ t := Int.le_floor.mpr (by linarith)
  have htH : t ≤ hi := by
    by_contra! h
    have hh : ((hi+1 : ℤ) : ℝ) ≤ t := by exact_mod_cast (show hi+1 ≤ t by omega)
    push_cast at hh
    linarith
  let S (z : ℤ) : ℝ := if z ≤ t then 1 else 0
  have hWt (z : ℤ) (hz : z ∈ J) : 0 ≤ (w z-2*B)*(a z-S z) := by
    dsimp only [w,S]
    by_cases h : z ≤ t
    · rw [if_pos h]
      have hz' : (z : ℝ) ≤ t := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (ha z hz).2)
    · rw [if_neg h,sub_zero]
      have hz' : (t : ℝ)+1 ≤ z := by exact_mod_cast (show t+1 ≤ z by omega)
      exact mul_nonneg (by linarith) (ha z hz).1
  have hSum := sum_nonneg (s := J) hWt
  have hSquare (z : ℤ) : (z : ℝ)*(z : ℝ)-((z-1 : ℤ) : ℝ)*((z-1 : ℤ) : ℝ) = w z := by
    dsimp only [w]
    push_cast
    ring
  have hCut := cutoff_times_field_telescope lo hi t htL htH hlo hhi (fun j => (j : ℝ))
  simp only [hSquare] at hCut
  have hExpand (z : ℤ) :
      (w z-2*B)*(a z-S z) =
      w z*(a z-I z)-(S z-I z)*w z-2*B*(a z-I z)+2*B*(S z-I z) := by ring
  simp only [hExpand,sum_add_distrib,sum_sub_distrib,← mul_sum] at hSum
  have hCut' : (∑ z ∈ J, (S z-I z)*w z) = (t : ℝ)^2 := hCut.symm.trans (by ring)
  have htSum : (∑ z ∈ J, S z)-(∑ z ∈ J, I z) = (t : ℝ) := by
    rw [← sum_sub_distrib]
    exact hShift t htL htH
  have hBSum : (∑ z ∈ J, a z)-(∑ z ∈ J, I z) = B := by
    rw [← sum_sub_distrib]
  rw [hCut',htSum,hBSum] at hSum
  change 0 ≤ (∑ z ∈ J, w z*(a z-I z))-(t : ℝ)^2-2*B*B+2*B*t at hSum
  change B^2 ≤ ∑ z ∈ J, w z*(a z-I z)
  nlinarith only [hSum,sq_nonneg (B-(t : ℝ))]

end WindowRanks
