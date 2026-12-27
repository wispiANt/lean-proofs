module

public import Mathlib.Tactic.Ring
public import PachTardos.Estimates

@[expose] public section

/-! Partial sums indexed by exclusive upper endpoints, so F 0 is zero. -/
noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} {I : Finset α} {w : α → ℝ} {x : α}

def F (w : α → ℝ) (I : Finset α) (n : ℕ) := ∑ j ∈ range n, total w I j

@[simp] lemma F_zero : F w I 0 = 0 := by simp [F]
@[simp] lemma total_zero : total w I 0 = 1 := by simp [total,wt]
lemma F_succ (n : ℕ) : F w I (n+1) = F w I n + total w I n := sum_range_succ _ _
@[simp] lemma F_one : F w I 1 = 1 := by rw [F_succ,F_zero,total_zero,zero_add]

variable [DecidableEq α]
lemma total_insert (hx : x ∉ I) (n : ℕ) :
    total w (insert x I) (n+1) = total w I (n+1) + w x * total w I n := by
  unfold total
  rw [powersetCard_succ_insert hx, sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun E he => ?_
    exact prod_insert (fun h => hx ((mem_powersetCard.mp he).1 h))
  · intro E he T ht h
    have hn (U) (hu : U ∈ I.powersetCard n) : x ∉ U :=
      fun h => hx ((mem_powersetCard.mp hu).1 h)
    simpa [erase_insert (hn E he),erase_insert (hn T ht)] using
      congrArg (fun U : Finset α => U.erase x) h
  · refine disjoint_left.mpr fun E he hh => ?_
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hh
    exact hx ((mem_powersetCard.mp he).1 (mem_insert_self _ _))

lemma F_insert (hx : x ∉ I) (n : ℕ) :
    F w (insert x I) (n+1) = F w I (n+1) + w x * F w I n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [F_succ (n+1), ih, total_insert hx, F_succ (I := I) (n+1), F_succ n]
    ring

def growth (w : α → ℝ) (I : Finset α) (c : ℝ) (n : ℕ) :=
  F w I (n+1) - c * F w I n

omit [DecidableEq α] in
@[simp] lemma growth_zero (c : ℝ) : growth w I c 0 = 1 := by simp [growth]

lemma growth_insert (hx : x ∉ I) (c : ℝ) (n : ℕ) :
    growth w (insert x I) c (n+1) = growth w I c (n+1) + w x * growth w I c n := by
  unfold growth
  rw [F_insert hx, F_insert hx]
  ring

omit [DecidableEq α] in
lemma growth_empty (c : ℝ) (n : ℕ) : growth w ∅ c (n+1) = 1-c := by
  have he (j : ℕ) : F w ∅ (j+1) = 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hem : (∅ : Finset α).powersetCard (j+1) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun E h => by
          have hle := card_le_card (mem_powersetCard.mp h).1
          rw [(mem_powersetCard.mp h).2,card_empty] at hle
          omega
      rw [F_succ,ih]
      simp [total,hem]
  simp only [growth,he,mul_one]

/-- Once the successive partial-sum ratio is below c it stays below c.
The insertion recurrence avoids division even at the boundary. -/
lemma growth_prev (hw : ∀ i ∈ I, 0 ≤ w i) (c : ℝ) (n : ℕ) :
    0 ≤ growth w I c (n+1) → 0 ≤ growth w I c n := by
  induction I using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp
    | succ n => simp only [growth_empty,imp_self]
  | @insert x I hx ih =>
    have hw' : ∀ i ∈ I, 0 ≤ w i := fun _ h => hw _ (mem_insert_of_mem h)
    have h0 := hw x (mem_insert_self _ _)
    intro h
    rw [growth_insert hx] at h
    have hg : 0 ≤ growth w I c n := by
      by_contra! hn
      have hneg := lt_of_not_ge (mt (ih hw' n) hn.not_ge)
      exact (add_neg_of_neg_of_nonpos hneg (mul_nonpos_of_nonneg_of_nonpos h0 hn.le)).not_ge h
    cases n with
    | zero => simp
    | succ n =>
      rw [growth_insert hx]
      exact add_nonneg hg (mul_nonneg h0 (ih hw' n hg))

lemma growth_remove (hw : ∀ i ∈ I, 0 ≤ w i) (hx : x ∈ I) {c : ℝ} {n : ℕ}
    (h : 0 ≤ growth w I c (n+1)) : 0 ≤ growth w (I.erase x) c n := by
  have h' := growth_insert (w := w) (notMem_erase x I) c n
  rw [insert_erase hx] at h'
  rw [h'] at h
  by_contra! hn
  have hneg := lt_of_not_ge (mt (growth_prev (I := I.erase x) (w := w)
    (fun _ hi => hw _ (mem_of_mem_erase hi)) c n) hn.not_ge)
  exact (add_neg_of_neg_of_nonpos hneg (mul_nonpos_of_nonneg_of_nonpos (hw x hx) hn.le)).not_ge h
end PT.Rank
