module

public import Joined.Last.Avg

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

/-- Sum of the pairings on discarded layers. Only their total weighted mass
and the second moment of the direction on those layers enter this bound. -/
theorem layer_tail_pairing {ι : Type*} {n m : ℕ} (s : Finset ι)
    (W : ι → ℝ) (p z : ι → Equiv.Perm (Fin n) → ℝ)
    (W0 : ∀ j ∈ s, 0 ≤ W j)
    (hp : ∀ j ∈ s, ∀ σ ∈ sides n m, |p j σ| ≤ 1) :
    (∑ j ∈ s, W j * |avg n m (fun σ => p j σ * z j σ)|) ≤
      √((∑ j ∈ s, W j * avg n m (fun σ => |p j σ|)) *
        (∑ j ∈ s, W j * avg n m (fun σ => (z j σ) ^ 2))) := by
  let x := fun j => √(W j * avg n m (fun σ => |p j σ|))
  let y := fun j => √(W j * avg n m (fun σ => (z j σ) ^ 2))
  have hxp : ∀ j ∈ s, 0 ≤ W j * avg n m (fun σ => |p j σ|) :=
    fun j hj => mul_nonneg (W0 j hj) (avg_nonneg fun _ _ => abs_nonneg _)
  have hzp : ∀ j ∈ s, 0 ≤ W j * avg n m (fun σ => (z j σ) ^ 2) :=
    fun j hj => mul_nonneg (W0 j hj) (avg_nonneg fun _ _ => sq_nonneg _)
  have comp : ∀ j ∈ s,
      W j * |avg n m (fun σ => p j σ * z j σ)| ≤ x j * y j := by
    intro j hj
    have variance : avg n m (fun σ => (p j σ) ^ 2) ≤ avg n m (fun σ => |p j σ|) := by
      apply avg_mono
      intro σ hσ
      rw [← sq_abs]
      simpa only [sq, one_mul] using
        mul_le_mul_of_nonneg_right (hp j hj σ hσ) (abs_nonneg (p j σ))
    have cs := (avg_mul_sq_le (m := m) (p j) (z j)).trans
      (mul_le_mul_of_nonneg_right variance (avg_nonneg fun _ _ => sq_nonneg _))
    rw [← Real.sqrt_sq_eq_abs]
    calc
      _ ≤ W j * √(avg n m (fun σ => |p j σ|) * avg n m (fun σ => (z j σ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt cs) (W0 j hj)
      _ = x j * y j := by
        dsimp only [x, y]
        rw [Real.sqrt_mul (W0 j hj), Real.sqrt_mul (W0 j hj)]
        rw [Real.sqrt_mul (avg_nonneg fun _ _ => abs_nonneg _)]
        have hW := Real.mul_self_sqrt (W0 j hj)
        rw [show √(W j) * √(avg n m (fun σ => |p j σ|)) *
          (√(W j) * √(avg n m (fun σ => (z j σ) ^ 2))) =
          (√(W j) * √(W j)) *
          (√(avg n m (fun σ => |p j σ|)) * √(avg n m (fun σ => (z j σ) ^ 2))) by ring,
          hW]
  refine (sum_le_sum comp).trans ?_
  have hcs := sum_mul_sq_le_sq_mul_sq s x y
  have nonneg : 0 ≤ ∑ j ∈ s, x j * y j := sum_nonneg fun _ _ => by positivity
  apply le_trans ((Real.sqrt_sq nonneg).symm.le)
  apply Real.sqrt_le_sqrt
  convert hcs using 1
  · congr 1 <;> apply sum_congr rfl
    · exact fun j hj => (Real.sq_sqrt (hxp j hj)).symm
    · exact fun j hj => (Real.sq_sqrt (hzp j hj)).symm

end Last
