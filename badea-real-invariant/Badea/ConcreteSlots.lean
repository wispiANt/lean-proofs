module

public import Badea.Comparison

@[expose] public section

/-! Algebra of two independent end copies, with the first slot written first. -/
open IspMinimal
noncomputable section
namespace Badea

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {d : ℕ} (A B C D : K →L[ℂ] K)

def endPair (d : ℕ) (A B : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K :=
  coord (fun j => if j = 0 then A else if j = Fin.last d then B else 0)

theorem endPair_mul : endPair d A B * endPair d C D = endPair d (A * C) (B * D) := by
  unfold endPair
  rw [coord_mul]
  apply coord_congr
  intro j
  split_ifs <;> simp

theorem endPair_add : endPair d A B + endPair d C D = endPair d (A + C) (B + D) := by
  unfold endPair
  rw [coord_add]
  apply coord_congr
  intro j
  split_ifs <;> simp

theorem endPair_sub : endPair d A B - endPair d C D = endPair d (A - C) (B - D) := by
  unfold endPair
  rw [coord_sub]
  apply coord_congr
  intro j
  split_ifs <;> simp

theorem endPair_smul (z : ℂ) : z • endPair d A B = endPair d (z • A) (z • B) := by
  unfold endPair
  rw [coord_smul]
  apply coord_congr
  intro j
  split_ifs <;> simp

theorem endPair_zero : endPair d (0 : K →L[ℂ] K) 0 = 0 := by
  simpa [endPair, lift] using (lift_zero (K := K) (d := d))

theorem lift_mul_endPair : lift d A * endPair d B C = endPair d (A * B) (A * C) := by
  unfold lift endPair
  rw [coord_mul]
  apply coord_congr
  intro j
  split_ifs <;> simp

theorem signed_pair_eq (d : ℕ) (t : K →L[ℂ] K) :
    yDiag t (fun j : Fin (d+1) => if j = 0 then -1 else if j = Fin.last d then 1 else 0) =
      endPair d (-t) t := by
  unfold yDiag endPair
  apply coord_congr
  intro j
  by_cases h : j = 0 <;> by_cases h' : j = Fin.last d <;> simp [h,h']

variable [FiniteDimensional ℂ K]

theorem endPair_bound (g : Geometry K) (φ : K →ₗ[ℂ] ℂ) (l : Fin (d+1) → ℝ)
    (h₀ : l 0 = 0) (h₁ : l (Fin.last d) = 0) (A B : K →L[ℂ] K)
    (ha : ‖realize g A‖ ≤ 1) (hb : ‖realize g B‖ ≤ 1) :
    ‖realize (slots g φ l) (endPair d A B)‖ ≤ 1 := by
  apply realize_bound _ _ zero_le_one
  intro x
  rw [one_mul]
  apply placement_bound
  · intro j v
    split_ifs
    · exact (realize_le g A v).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
    · exact (realize_le g B v).trans (mul_le_of_le_one_left (norm_nonneg _) hb)
    · simp
  · intro j hj
    split_ifs with h h'
    · exact (hj (h ▸ h₀)).elim
    · exact (hj (h' ▸ h₁)).elim
    · rfl

end Badea
