module

public import Joined.Recover.BoundedWidthMiddle
public import Joined.Recover.SectionGrid

@[expose] public section

open Finset

namespace Window.Recover

def endPrefixCount {n : ℕ} (side : Bool) (X : Row n) (y : ℕ) : ℕ :=
  (X.filter fun x => endLabel n side x < y).card

theorem endPrefixCount_left {n : ℕ} (X : Row n) (y : ℕ) :
    endPrefixCount false X y = Window.prefixCount y X := by
  rw [← Diffuse.countPrefix_eq_window]
  rfl

theorem endPrefixCount_right {n : ℕ} (X : Row n) {y : ℕ} (hy : y ≤ n) :
    endPrefixCount true X y = X.card-Window.prefixCount (n-y) X := by
  have hset : X.filter (fun x => endLabel n true x < y) =
      X \ (X.filter fun x => x.val < n-y) := by
    ext x
    simp only [mem_filter,mem_sdiff,endLabel,if_true,not_and]
    have hx := x.isLt
    by_cases hX : x ∈ X
    · simp only [hX,true_and,true_implies]
      omega
    · simp only [hX,false_and]
  rw [← Diffuse.countPrefix_eq_window]
  unfold endPrefixCount Diffuse.countPrefix
  rw [hset,card_sdiff_of_subset (filter_subset _ _)]

theorem endCut_monotone (r B : ℕ) : Monotone (endCut r B) :=
  fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

theorem endPrefix_step {n : ℕ} (side : Bool) (X : Row n) {a b : ℕ} (hab : a ≤ b) :
    endPrefixCount side X b = endPrefixCount side X a+
      (X.filter fun x => a ≤ endLabel n side x ∧ endLabel n side x < b).card := by
  unfold endPrefixCount
  have he : X.filter (fun x => endLabel n side x < b) =
      X.filter (fun x => endLabel n side x < a) ∪
        X.filter (fun x => a ≤ endLabel n side x ∧ endLabel n side x < b) := by
    ext x
    simp only [mem_filter,mem_union]
    by_cases h : x ∈ X
    · simp only [h,true_and]
      omega
    · simp only [h,false_and,or_self]
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hy
  exact (not_le_of_gt (mem_filter.mp hx).2) (mem_filter.mp hy).2.1

theorem endPrefixCount_grid {n : ℕ} (r B j : ℕ) (side : Bool) (X : Row n) :
    endPrefixCount side X (endCut r B j) =
      ∑ i ∈ range j, (X.filter fun x => endCut r B i ≤ endLabel n side x ∧
        endLabel n side x < endCut r B (i+1)).card := by
  induction j with
  | zero => simp [endPrefixCount,endCut]
  | succ j ih =>
    rw [endPrefix_step side X (endCut_monotone r B (Nat.le_succ j)), ih, sum_range_succ]

theorem endPrefixCount_type {n : ℕ} {r B : ℕ} (side : Bool) (X : Row n)
    {j : ℕ} (hj : j ≤ B^2) :
    endPrefixCount side X (endCut r B j) =
      ∑ k : Fin (B^2), if k.val < j then endCounts r B X (side,k) else 0 := by
  let f (k : ℕ) := if k < j then (X.filter fun x =>
    endCut r B k ≤ endLabel n side x ∧ endLabel n side x < endCut r B (k+1)).card else 0
  have hf (k : Fin (B^2)) : (if k.val < j then endCounts r B X (side,k) else 0) = f k.val := by
    dsimp [f]
    split_ifs
    · unfold endCounts endCell
      congr 1
      ext x
      simp [and_assoc]
    · rfl
  simp_rw [hf]
  rw [endPrefixCount_grid,Fin.sum_univ_eq_sum_range]
  have he : (range (B^2)).filter (· < j) = range j := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  dsimp [f]
  rw [← sum_filter,he]

/-- The end grid records precisely the counts used in the two price scores. -/
theorem encoded_endPrefixCount {n : ℕ} {r B j : ℕ} (side : Bool) (X : Row n)
    (hj : j ≤ B^2) {z : EndCell B → Fin (4*B+1)}
    (hτ : rowEndType r B X = some z) :
    endPrefixCount side X (endCut r B j) =
      ∑ k : Fin (B^2), if k.val < j then (z (side,k)).val else 0 := by
  unfold rowEndType encodeEndCounts at hτ
  split at hτ
  · rw [endPrefixCount_type side X hj]
    obtain rfl := Option.some.inj hτ
    rfl
  · cases hτ

end Window.Recover
