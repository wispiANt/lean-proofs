module

public import Brualdi.Feedback

@[expose] public section

namespace BipartiteFeedback

variable {r c : ℕ}
open Finset

private theorem active_square (S D : Finset (Fin r)) (hSD : S ⊆ D)
    (f : Fin r → Fin r → ℝ)
    (hn : ∀ i j, 0 ≤ f i j) (hs : ∀ i j, f i j + f j i = 1) :
    (S.card : ℝ)^2 ≤ 2 * ∑ i ∈ S, ∑ j ∈ D, f i j := by
  have h := sum_le_sum (s := S) (fun i _ =>
    sum_le_sum_of_subset_of_nonneg hSD (fun j _ _ => hn i j))
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, (f i j + f j i) := by simp [hs, sq]
    _ = 2 * ∑ i ∈ S, ∑ j ∈ S, f i j := by
      simp only [sum_add_distrib]
      rw [sum_comm (s := S) (t := S) (f := fun i j => f j i), two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

private theorem active_witnesses (P N : Fin c → Finset (Fin r))
    (D : Finset (Fin r))
    (f : (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → Fin r → ℝ) :
    (∑ w ∈ D, totalLength P N (fun u v => f u v w)) =
      totalLength P N (fun u v => ∑ w ∈ D, f u v w) := by
  unfold totalLength
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_add_distrib]
  exact congrArg₂ (· + ·) sum_comm sum_comm

/-- Restrict the witnesses in the slack count to any set of rows containing
every arc endpoint on the row side. This includes the empty active set. -/
theorem active_slack (P N : Fin c → Finset (Fin r))
    (D : Finset (Fin r)) (hd : ∀ x, P x ⊆ D ∧ N x ⊆ D)
    (p : (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → ℝ)
    (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1)
    (hs : ∀ u v, p u v + p v u = 1)
    (ht : ∀ u v w, p u w ≤ p u v + p v w) :
    (∑ x, (((P x).card : ℝ)^2 + ((N x).card : ℝ)^2)) ≤
      2 * (D.card : ℝ) * (totalLength P N p + imbalance P N) := by
  let s (u v : Fin r ⊕ Fin c) (w : Fin r) := p u v + p v (.inl w) - p u (.inl w)
  have hn (u v) (w : Fin r) : 0 ≤ s u v w := sub_nonneg.mpr (ht _ _ _)
  calc
    _ ≤ 2 * totalLength P N (fun u v => ∑ w ∈ D, s u v w) := by
      unfold totalLength
      rw [Finset.mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_add]
      refine add_le_add (active_square (P x) D (hd x).1 (fun i => s (.inl i) (.inr x))
        (fun _ _ => hn _ _ _) ?_) (active_square (N x) D (hd x).2 (fun i => s (.inr x) (.inl i))
        (fun _ _ => hn _ _ _) ?_)
      · intro i j
        dsimp [s]
        linarith [hs (.inl i) (.inr x), hs (.inl j) (.inr x), hs (.inl i) (.inl j)]
      · intro i j
        dsimp [s]
        linarith [hs (.inl i) (.inl j)]
    _ = 2 * ∑ w ∈ D, totalLength P N (fun u v => s u v w) := by
      rw [active_witnesses P N D s]
    _ ≤ 2 * ∑ _w ∈ D, (totalLength P N p + imbalance P N) := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun w _ => gradient_le P N p (fun z => p z (.inl w))
           (fun z => hp z (.inl w))) (by norm_num)
    _ = _ := by simp [mul_assoc, mul_add]

end BipartiteFeedback
