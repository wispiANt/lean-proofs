module

public import Brualdi.Transfer.Bins

@[expose] public section

namespace BipartiteFeedback

open Finset Brualdi.Partition

variable {r c : ℕ}

private theorem bin_indicator {m : ℕ} (f : Alloc r m) (k : Fin m)
    (S : Finset (Fin r)) :
    (∑ i ∈ univ.filter (fun i => f i = k), if i ∈ S then (1 : ℝ) else 0) =
      ((S.filter fun i => f i = k).card : ℝ) := by
  rw [sum_boole]
  have he : (univ.filter (fun i => f i = k)).filter (fun i => i ∈ S) =
      S.filter fun i => f i = k := by
    ext i
    simp [and_comm]
  rw [he]

/-- The same signed array witnesses the column imbalance for every allocation
of rows. Whole rows retain their balance within the corresponding bin. -/
theorem sign_bins (P N : Fin c → Finset (Fin r))
    (hrow : ∀ i, rowCount P i = rowCount N i)
    (hcol : ∀ x, (P x).card = (N x).card) :
    ∃ x : Fin r → Fin c → ℝ, (∀ i j, |x i j| ≤ 1) ∧
      (∀ j, ∑ i, x i j = 0) ∧
      ∀ {m : ℕ} (f : Alloc r m) (k : Fin m),
        2 * imbalance (restrictRows f k P) (restrictRows f k N) =
          ∑ j, |binSum f k (fun i => x i j)| := by
  refine ⟨fun i j => (if i ∈ P j then (1 : ℝ) else 0) -
    (if i ∈ N j then (1 : ℝ) else 0), ?_, ?_, ?_⟩
  · intro i j
    by_cases hp : i ∈ P j <;> by_cases hn : i ∈ N j <;> norm_num [hp, hn]
  · intro j
    simp [sum_sub_distrib, hcol]
  · intro m f k
    have hr (i : Fin r) :
        rowCount (restrictRows f k P) i = rowCount (restrictRows f k N) i := by
      by_cases hi : f i = k
      · simpa [rowCount, restrictRows, hi] using hrow i
      · simp [rowCount, restrictRows, hi]
    simp only [imbalance, hr, sub_self, abs_zero, sum_const_zero, zero_add,
      binSum, sum_sub_distrib, bin_indicator, restrictRows]
    ring

end BipartiteFeedback
