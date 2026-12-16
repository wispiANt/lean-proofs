module

public import EK.SizeDensity
public import EK.SizeRatio
public import EK.SizeCount

@[expose] public section


open Finset
noncomputable section
namespace EK

variable {k : ℕ} {F : Family k}

theorem density_mul (F : Family k) {j : ℕ} (hj : j ≤ 4*k+1) :
    density F j * Size.w k j = ((F.filter (fun A => A.card = j)).card : ℝ) :=
  div_mul_cancel₀ _ (Size.pos hj).ne'

namespace Size

theorem low_sum (hk : 3 ≤ k) (hf : NoFour F) (hu : ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) :
    (∑ j ∈ range (k-1), ((F.filter (fun A => A.card = j)).card : ℝ)) ≤
      3 * density (univ \ F) (k+1) * (((k:ℝ)-1)/(2*k+4) * w k (k-1)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail hk)
    (mul_nonneg (by norm_num) (density_nonneg _ _)))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [← density_mul F (by omega : i ≤ 4*k+1)]
  exact mul_le_mul_of_nonneg_right ((density_mono hu (by omega : i ≤ k-2) (by omega)).trans
    (density_low hk hf)) (pos (by omega)).le

theorem budget (hk : 3 ≤ k) (big : target k ≤ F.card) :
    (7*k+1 : ℝ)/(4*(4*k+1)) * w k k +
    ((k:ℝ)-1)*(k-2)/(4*k*(4*k+1)) * w k (k-1) +
    density (univ \ F) (k+1) * w k (k+1) +
    density (univ \ F) (k+2) * w k (k+2) ≤
    (∑ j ∈ range (k-1), ((F.filter (fun A => A.card = j)).card : ℝ)) +
      density F (k-1) * w k (k-1) + density F k * w k k := by
  have hh := (Nat.cast_le (α := ℝ)).mpr (size_count hk big)
  simp only [Nat.cast_add, Nat.cast_sum, sum_range_succ] at hh
  have e : (∑ j ∈ range k, ((F.filter (fun A => A.card = j)).card : ℝ)) =
      (∑ j ∈ range (k-1), ((F.filter (fun A => A.card = j)).card : ℝ)) +
      ((F.filter (fun A => A.card = k-1)).card : ℝ) := by
    rw [← sum_range_succ, Nat.sub_add_cancel (by omega)]
  rw [e, middle hk, lower hk] at hh
  rw [density_mul _ (by omega), density_mul _ (by omega), density_mul _ (by omega),
      density_mul _ (by omega)]
  exact hh

end Size

/-- Inequality (1), with weak inequality to include equality at the target. -/
theorem size_ineq (hk : 3 ≤ k) (hf : NoFour F) (hu : ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F)
    (big : target k ≤ F.card) :
    (7*k+1 : ℝ)/(4*(4*k+1)) + (k:ℝ)/(3*k+2) * (((k:ℝ)-1)*(k-2)/(4*k*(4*k+1))) +
      ((3*k+1 : ℝ)/(k+1) - 3*((k:ℝ)/(3*k+2))*(k-1)/(2*k+4)) * density (univ \ F) (k+1) +
      (3*k*(3*k+1) : ℝ)/((k+1)*(k+2)) * density (univ \ F) (k+2) ≤
    density F k + (k:ℝ)/(3*k+2) * density F (k-1) := by
  have h := Size.budget hk big
  have l := Size.low_sum hk hf hu
  rw [Size.prev hk, Size.next₂, Size.next] at h
  rw [Size.prev hk] at l
  apply (mul_le_mul_iff_left₀ (Size.pos (show k ≤ 4*k+1 by omega))).mp
  linear_combination h + l

end EK
