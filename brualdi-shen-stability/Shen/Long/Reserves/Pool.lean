module

public import Shen.Matching
public import Shen.Capacity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace BrualdiShen.Long.Reserves

open Finset

variable {m n : ℕ} (A : Board m n)

def pool (x y : Fin m) := univ.filter fun c => A x c ≠ A y c

/-- The first anchor may be prescribed. Centering the disagreement count
gives a correlation whose sum over all second anchors vanishes. -/
theorem anchors (h : Balanced A) (hn : 0 < n) (x : Fin m) :
    ∃ y, x ≠ y ∧ n ≤ 2 * (pool A x y).card := by
  let f (y : Fin m) := ∑ c, A x c * A y c
  have hz : ∑ y, f y = 0 := by
    unfold f
    rw [sum_comm]
    simp [← mul_sum, h.cols]
  obtain ⟨y,hy,hm⟩ := exists_min_image univ f ⟨x,mem_univ _⟩
  have hle : f y ≤ 0 := by
    by_contra! hf
    exact (sum_pos (fun z hz => lt_of_lt_of_le hf (hm z hz)) ⟨y,hy⟩).ne' hz
  have he : f y = (n : ℤ) - 2 * (pool A x y).card := by
    have hc : ((pool A x y).card : ℤ) = ∑ c, if A x c ≠ A y c then (1 : ℤ) else 0 := by
      rw [← sum_filter]
      simp [pool]
    rw [hc, mul_sum, show (n : ℤ) = ∑ _c : Fin n, (1 : ℤ) by simp, ← sum_sub_distrib]
    apply sum_congr rfl
    intro c _
    rcases h.signs x c with hx|hx <;> rcases h.signs y c with hy|hy <;> simp [hx,hy]
  refine ⟨y, ?_, by omega⟩
  rintro rfl
  simp [pool] at he
  omega

end BrualdiShen.Long.Reserves
