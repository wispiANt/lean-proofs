module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- For product weights, coordinate conditional means can be summed inside
each joint history fiber. The weights of fibers may vanish. -/
theorem product_history_mean {ι β γ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq γ]
    (w f : ι → β → ℝ) (H : β → γ) (h : ι → γ) (g : ι → ℝ)
    (hmean : ∀ i, (∑ b, if H b = h i then w i b*f i b else 0) =
      g i*(∑ b, if H b = h i then w i b else 0)) :
    (∑ x : ι → β, if (fun i => H (x i)) = h then (∏ i, w i (x i))*(∑ i, f i (x i)) else 0) =
      ∑ x : ι → β, if (fun i => H (x i)) = h then (∏ i, w i (x i))*(∑ i, g i) else 0 := by
  classical
  let A (i : ι) (b : β) := if H b = h i then w i b else 0
  have hA (x : ι → β) : (∏ i, A i (x i)) =
      if (fun i => H (x i)) = h then ∏ i, w i (x i) else 0 := by
    by_cases hx : (fun i => H (x i)) = h
    · rw [if_pos hx]
      exact Finset.prod_congr rfl fun i _ => if_pos (congrFun hx i)
    · obtain ⟨i, hi⟩ : ∃ i, H (x i) ≠ h i := by
        by_contra! hall
        exact hx (funext hall)
      rw [if_neg hx]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  have hlocal (i : ι) : (∑ b, A i b*f i b) = g i*(∑ b, A i b) := by
    simpa only [A, ite_mul, zero_mul] using hmean i
  have hcoord (i : ι) :
      (∑ x : ι → β, (∏ j, A j (x j))*f i (x i)) =
        g i*(∑ x : ι → β, ∏ j, A j (x j)) := by
    let B (j : ι) (b : β) := if j = i then A j b*f j b else A j b
    have hprod (x : ι → β) :
        (∏ j, B j (x j)) = (∏ j, A j (x j))*f i (x i) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
        ← Finset.prod_erase_mul _ (fun j => A j (x j)) (Finset.mem_univ i)]
      have hr : (∏ j ∈ Finset.univ.erase i, B j (x j)) =
          ∏ j ∈ Finset.univ.erase i, A j (x j) :=
        Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
      rw [hr]
      simp only [B, ite_true, mul_assoc]
    simp_rw [← hprod]
    rw [← Fintype.prod_sum B, ← Fintype.prod_sum A]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ (fun j => ∑ b, A j b) (Finset.mem_univ i)]
    have hr : (∏ j ∈ Finset.univ.erase i, ∑ b, B j b) =
         ∏ j ∈ Finset.univ.erase i, ∑ b, A j b := by
      exact Finset.prod_congr rfl fun j hj =>
        Finset.sum_congr rfl fun b _ => if_neg (Finset.mem_erase.mp hj).1
    rw [hr]
    simp only [B, ite_true, hlocal]
    ring
  have hfact (x : ι → β) (z : ℝ) :
      (if (fun i => H (x i)) = h then (∏ i, w i (x i))*z else 0) =
        (∏ i, A i (x i))*z := by
    rw [hA]
    split <;> simp
  simp_rw [hfact, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ x : ι → β, (∏ j, A j (x j))*f i (x i) := Finset.sum_comm
    _ = ∑ i, ∑ x : ι → β, (∏ j, A j (x j))*g i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hcoord, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    _ = _ := Finset.sum_comm

end
end WindowMerge
