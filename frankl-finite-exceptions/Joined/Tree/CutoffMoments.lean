module

public import Joined.Tree.RejectionMoments

@[expose] public section

open Finset

namespace WindowTree

/-- Integer layer-cake identity for a bounded nonnegative random variable.
The tail at j is the probability of W ≥ j. -/
theorem integer_tail_moment {Ω : Type*} (S : Finset Ω) (μ : Ω → ℝ)
    (W : Ω → ℕ) (n h : ℕ) (hh : 0 < h) (hW : ∀ x ∈ S, W x ≤ n) :
    (∑ x ∈ S, μ x * (W x : ℝ)^h) =
      ∑ i ∈ range n, (((i + 1 : ℕ) : ℝ)^h - (i : ℝ)^h) *
        (∑ x ∈ S.filter (fun x => i < W x), μ x) := by
  let g (i : ℕ) : ℝ := ((i + 1 : ℕ) : ℝ)^h - (i : ℝ)^h
  have ht (z : ℕ) : (∑ i ∈ range z, g i) = (z : ℝ)^h := by
    induction z with
    | zero => simp [Nat.ne_of_gt hh]
    | succ z ih => rw [sum_range_succ, ih]; dsimp [g]; ring
  have hr (x : Ω) (hx : x ∈ S) : (range n).filter (· < W x) = range (W x) := by
    have hWx := hW x hx
    ext i
    simp only [mem_filter, mem_range]
    omega
  calc
    _ = ∑ x ∈ S, ∑ i ∈ range n, if i < W x then μ x * g i else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter, ← mul_sum, hr x hx, ht]
    _ = ∑ i ∈ range n, ∑ x ∈ S.filter (fun x => i < W x), μ x * g i := by
      simp_rw [sum_filter]
      exact sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_mul]
      exact mul_comm _ _

private theorem pow_succ_gap_le (u : ℝ) (hu : 0 ≤ u) (h : ℕ) :
    (u + 1)^(h + 1) - u^(h + 1) ≤ (h + 1) * (u + 1)^h := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [show k.succ + 1 = k + 1 + 1 by omega, pow_succ (u + 1) (k+1), pow_succ u (k+1)]
    have hx : u^(k+1) ≤ (u + 1)^(k+1) := pow_le_pow_left₀ hu (by linarith) _
    have hy := mul_le_mul_of_nonneg_right ih (show 0 ≤ u + 1 by positivity)
    push_cast at hy ⊢
    have hp : (u + 1)^k * (u + 1) = (u + 1)^(k + 1) := (pow_succ _ _).symm
    calc
      _ = ((u + 1)^(k+1) - u^(k+1)) * (u+1) + u^(k+1) := by ring
      _ ≤ ((k : ℝ)+1) * (u+1)^k * (u+1) + (u+1)^(k+1) := add_le_add hy hx
      _ = _ := by rw [mul_assoc, hp]; ring

/-- Convert the finite rejection-tail bound into a moment of the
negative part of an integer cutoff, or of another bounded integer loss. -/
theorem cutoff_rejection_moment {Ω : Type*} (S : Finset Ω) (μ : Ω → ℝ)
    (W : Ω → ℕ) (a n h p : ℕ) (ha : 0 < a) (hh : 2 ≤ h) (hp : h + 1 ≤ p)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hμ : ∀ x ∈ S, 0 ≤ μ x)
    (hnorm : ∑ x ∈ S, μ x = 1) (hW : ∀ x ∈ S, W x ≤ n)
    (htail : ∀ j, 1 ≤ j → j ≤ n →
      (∑ x ∈ S.filter (fun x => j ≤ W x), μ x) ≤ C * ((a : ℝ) / j)^p + B / j) :
    (∑ x ∈ S, μ x * (W x : ℝ)^h) ≤
      h * ((1 + C) * (a : ℝ)^h + B * (n : ℝ)^(h - 1)) := by
  let d (j : ℕ) := ∑ x ∈ S.filter (fun x => j ≤ W x), μ x
  have hd (j : ℕ) : 0 ≤ d j := sum_nonneg (fun x hx => hμ x (mem_filter.mp hx).1)
  have hu (j : ℕ) : d j ≤ 1 := by
    rw [← hnorm]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hμ x hx)
  have hm := weighted_rejection_moment a n h p ha hh hp d C B hC hB (fun j _ _ => hu j) htail
  rw [integer_tail_moment S μ W n h (by omega) hW]
  calc
    _ ≤ ∑ i ∈ range n, (h * ((i + 1 : ℕ) : ℝ)^(h - 1)) * d (i + 1) := by
      apply sum_le_sum
      intro i _
      have he : (S.filter fun x => i < W x) = S.filter (fun x => i + 1 ≤ W x) := by
        ext x
        simp only [mem_filter, Nat.add_one, Nat.succ_le_iff]
      rw [he]
      apply mul_le_mul_of_nonneg_right ?_ (hd (i + 1))
      have hgap := pow_succ_gap_le (i : ℝ) (Nat.cast_nonneg _) (h - 1)
      have he : (↑(h - 1) : ℝ) + 1 = h := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ h)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ h), he, ← Nat.cast_succ] at hgap
      exact hgap
    _ ≤ _ := by
      rw [show (∑ i ∈ range n, (h * ((i + 1 : ℕ) : ℝ)^(h - 1)) * d (i + 1)) =
          (h : ℝ) * (∑ i ∈ range n, ((i + 1 : ℕ) : ℝ)^(h - 1) * d (i + 1)) by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => mul_assoc _ _ _)]
      exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)

end WindowTree
