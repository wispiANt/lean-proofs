module

public import Brualdi.Completion

@[expose] public section

namespace BipartiteFeedback

variable {r c : ℕ}
open Finset

private theorem square_slack (S : Finset (Fin r)) (f : Fin r → Fin r → ℝ)
    (hn : ∀ i j, 0 ≤ f i j) (hs : ∀ i j, f i j + f j i = 1) :
    (S.card : ℝ)^2 ≤ 2 * ∑ i ∈ S, ∑ j, f i j := by
  have h := sum_le_sum (s := S) (fun i _ =>
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ => hn i j))
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, (f i j + f j i) := by simp [hs, sq]
    _ = 2 * ∑ i ∈ S, ∑ j ∈ S, f i j := by
      simp only [sum_add_distrib]
      rw [sum_comm (s := S) (t := S) (f := fun i j => f j i), two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

private theorem row_sum (P : Fin c → Finset (Fin r)) (a : Fin r → ℝ) :
    (∑ x, ∑ i ∈ P x, a i) = ∑ i, rowCount P i * a i := by
  unfold rowCount
  simp_rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  rw [sum_comm]
  simp

private theorem centered_le (a t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    a * (t - 1 / 2) ≤ |a| / 2 := by
  have h : |t - 1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  calc
    _ ≤ |a * (t - 1/2)| := le_abs_self _
    _ = |a| * |t - 1/2| := abs_mul _ _
    _ ≤ |a| * (1/2) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring


/-- The gradient of any unit-interval potential costs at most the imbalance. -/
theorem gradient_le (P N : Fin c → Finset (Fin r))
    (p : (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → ℝ)
    (M : (Fin r ⊕ Fin c) → ℝ) (hM : ∀ u, 0 ≤ M u ∧ M u ≤ 1) :
    totalLength P N (fun u v => p u v + M v - M u) ≤
      totalLength P N p + imbalance P N := by
  let a (i : Fin r) := M (.inl i) - 1/2
  let b (x : Fin c) := M (.inr x) - 1/2
  have col (x : Fin c) :
      (∑ i ∈ P x, (p (.inl i) (.inr x) + M (.inr x) - M (.inl i))) +
      (∑ i ∈ N x, (p (.inr x) (.inl i) + M (.inl i) - M (.inr x))) =
      ((∑ i ∈ P x, p (.inl i) (.inr x)) + ∑ i ∈ N x, p (.inr x) (.inl i)) +
      (((P x).card : ℝ) - (N x).card) * b x +
      ((∑ i ∈ N x, a i) - ∑ i ∈ P x, a i) := by
    simp only [a, b, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  have R : (∑ i, rowCount N i * a i) - ∑ i, rowCount P i * a i ≤
      (∑ i, |rowCount P i - rowCount N i|) / 2 := by
    rw [← sum_sub_distrib, sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [← sub_mul, abs_sub_comm]
    exact centered_le _ _ (hM (.inl i))
  have C : (∑ x, (((P x).card : ℝ) - (N x).card) * b x) ≤
      (∑ x, |((P x).card : ℝ) - (N x).card|) / 2 := by
    rw [sum_div]
    exact sum_le_sum fun x _ => centered_le _ _ (hM (.inr x))
  unfold totalLength imbalance
  simp_rw [col]
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, row_sum N a, row_sum P a]
  linarith


private theorem sum_witnesses (P N : Fin c → Finset (Fin r))
    (f : (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → Fin r → ℝ) :
    (∑ w, totalLength P N (fun u v => f u v w)) =
      totalLength P N (fun u v => ∑ w, f u v w) := by
  unfold totalLength
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_add_distrib]
  exact congrArg₂ (· + ·) sum_comm sum_comm

theorem slack_count (P N : Fin c → Finset (Fin r))
    (p : (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → ℝ)
    (hp : ∀ u v, 0 ≤ p u v ∧ p u v ≤ 1)
    (hs : ∀ u v, p u v + p v u = 1)
    (ht : ∀ u v w, p u w ≤ p u v + p v w) :
    (∑ x, (((P x).card : ℝ)^2 + ((N x).card : ℝ)^2)) ≤
      2 * (r : ℝ) * (totalLength P N p + imbalance P N) := by
  let s (u v : Fin r ⊕ Fin c) (w : Fin r) := p u v + p v (.inl w) - p u (.inl w)
  have hn (u v) (w : Fin r) : 0 ≤ s u v w := sub_nonneg.mpr (ht _ _ _)
  calc
    _ ≤ 2 * totalLength P N (fun u v => ∑ w, s u v w) := by
      unfold totalLength
      rw [Finset.mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_add]
      refine add_le_add (square_slack (P x) (fun i => s (.inl i) (.inr x))
        (fun _ _ => hn _ _ _) ?_) (square_slack (N x) (fun i => s (.inr x) (.inl i))
        (fun _ _ => hn _ _ _) ?_)
      · intro i j
        dsimp [s]
        linarith [hs (.inl i) (.inr x), hs (.inl j) (.inr x), hs (.inl i) (.inl j)]
      · intro i j
        dsimp [s]
        linarith [hs (.inl i) (.inl j)]
    _ = 2 * ∑ w, totalLength P N (fun u v => s u v w) := by
      rw [sum_witnesses P N s]
    _ ≤ 2 * ∑ _w : Fin r, (totalLength P N p + imbalance P N) := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun w _ => gradient_le P N p (fun z => p z (.inl w))
           (fun z => hp z (.inl w))) (by norm_num)
    _ = _ := by simp [mul_assoc, mul_add]

/-- A lower bound for fractional feedback arc sets, allowing imbalance.
The cycle constraint includes directed cycles of length two. -/
theorem fractional_feedback_bound (hr : 0 < r) (_hc : 0 < c)
    (P N : Fin c → Finset (Fin r))
    (L : (Fin r ⊕ Fin c) → (Fin r ⊕ Fin c) → ℝ)
    (hL : ∀ u v, Arc P N u v → 0 ≤ L u v)
    (hcycle : ∀ (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c)),
      2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
      (∀ k < n, Arc P N (v k) (v (k + 1))) →
      1 ≤ ∑ k ∈ Finset.range n, L (v k) (v (k + 1))) :
    (∑ x, (((P x).card : ℝ) ^ 2 + ((N x).card : ℝ) ^ 2)) ≤
      2 * (r : ℝ) * (totalLength P N L + imbalance P N) := by
  have hloop (u) : ¬ Arc P N u u := by cases u <;> simp [Arc]
  obtain ⟨p,hp,hs,ht,hdom⟩ := complete_lengths hloop hL hcycle
  apply (slack_count P N p hp hs ht).trans
  refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity)
  exact sum_le_sum fun x _ => add_le_add
    (sum_le_sum fun i hi => hdom (.inl i) (.inr x) hi)
    (sum_le_sum fun i hi => hdom (.inr x) (.inl i) hi)

end BipartiteFeedback
