module

public import Brualdi.Transfer.Bins

@[expose] public section

namespace BipartiteFeedback

open Brualdi.Partition Finset

variable {r c m : ℕ}

/-- For one column and one direction, the tangent inequality for a square
pools the normalized counts. In an empty bin both counts vanish. -/
private theorem pool_column (hr : 0 < r) (f : Alloc r m)
    (P : Fin c → Finset (Fin r)) (x : Fin c) :
    ((P x).card : ℝ)^2 / (2 * (r : ℝ)) ≤
      ∑ k, ((restrictRows f k P x).card : ℝ)^2 / (2 * size f k) := by
  let d (k : Fin m) : ℝ := (restrictRows f k P x).card
  let a : ℝ := (P x).card / (r : ℝ)
  have hd : ∑ k, d k = ((P x).card : ℝ) := by
    simp only [d, restrictRows, ← sum_boole]
    rw [sum_comm]
    simp
  have hs : ∑ k, size f k = (r : ℝ) := by
    simp only [size, ← sum_boole]
    rw [sum_comm]
    simp
  calc
    _ = ∑ k, (d k * a - size f k * (a^2 / 2)) := by
      rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hd, hs]
      unfold a
      field_simp
      ring
    _ ≤ _ := by
      refine sum_le_sum fun k _ => ?_
      change _ ≤ (d k)^2 / (2 * size f k)
      have hb : d k ≤ size f k := by
        unfold d size
        apply Nat.cast_le.mpr
        apply card_le_card
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      have hn : 0 ≤ d k := Nat.cast_nonneg _
      rcases (hn.trans hb).eq_or_lt with h | h
      · have hz := le_antisymm (hb.trans h.ge) hn
        simp [← h, hz]
      · rw [le_div_iff₀ (by positivity : 0 < 2 * size f k)]
        nlinarith only [sq_nonneg (d k - size f k * a)]

private theorem pool_row (f : Alloc r m)
    (P : Fin c → Finset (Fin r)) (i : Fin r) :
    (∑ k, (rowCount (restrictRows f k P) i)^2) = (rowCount P i)^2 := by
  rw [sum_eq_single (f i)]
  · simp [rowCount, restrictRows]
  · intro k _ hk
    simp [rowCount, restrictRows, Ne.symm hk]
  · simp

/-- Pool both degree estimates across the bins of a row partition.
The column estimate uses weighted Cauchy–Schwarz, while every row keeps
its entire degree in its own bin. Empty bins are allowed. -/
theorem pool_degrees (hr : 0 < r) (hc : 0 < c)
    (P N : Fin c → Finset (Fin r)) (f : Alloc r m) :
    max ((∑ x, (((P x).card : ℝ)^2 + ((N x).card : ℝ)^2)) / (2 * (r : ℝ)))
      ((∑ i, ((rowCount P i)^2 + (rowCount N i)^2)) / (2 * (c : ℝ))) ≤
      ∑ k, max ((∑ x, (((restrictRows f k P x).card : ℝ)^2 +
        ((restrictRows f k N x).card : ℝ)^2)) / (2 * size f k))
        ((∑ i, ((rowCount (restrictRows f k P) i)^2 +
          (rowCount (restrictRows f k N) i)^2)) / (2 * (c : ℝ))) := by
  apply max_le
  · refine le_trans ?_ (sum_le_sum fun k _ => le_max_left _ _)
    simp_rw [Finset.sum_div]
    rw [sum_comm (s := univ) (t := univ) (f := fun (k : Fin m) (x : Fin c) =>
      (((restrictRows f k P x).card : ℝ)^2 + ((restrictRows f k N x).card : ℝ)^2) /
        (2 * size f k))]
    refine sum_le_sum fun x _ => ?_
    simp_rw [add_div, sum_add_distrib]
    exact add_le_add (pool_column hr f P x) (pool_column hr f N x)
  · refine le_trans ?_ (sum_le_sum fun k _ => le_max_right _ _)
    rw [← Finset.sum_div, sum_comm]
    apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos (by norm_num) (Nat.cast_pos.mpr hc)))
    simp_rw [sum_add_distrib, pool_row]
    exact le_rfl

end BipartiteFeedback
