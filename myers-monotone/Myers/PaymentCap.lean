module

public import Myers.PaymentLocal

@[expose] public section

/-! The cap bound for the only edge counts needed by the search.
Delete the last point, with d earlier incident pairs. The number of triples
lost is bounded both by d choose 2 and by the number of remaining pairs.
This recurrence avoids using a minimum-degree vertex. -/
namespace Myers.Payment

def capData : List ℕ := [
  0, 0, 0, 1, 1, 2, 4, 4, 5, 7, 10, 10, 11, 13,
  16, 20, 20, 21, 23, 26, 30, 35, 35, 36, 38, 41, 45, 50,
  56, 56, 57, 59, 62, 66, 71, 77, 84, 84, 85, 87, 90, 94,
  99, 105, 112, 120, 120, 121, 123, 126, 130, 135, 141, 148, 156, 165,
  165, 166, 168, 171, 175, 180, 186, 193, 201, 210, 220, 220, 221, 223,
  226, 230, 235, 241, 248, 256, 265, 275, 286, 286, 287, 289, 292, 296,
  301, 307, 314, 322, 331, 341, 352, 364]

def cap (p : ℕ) := capData[p]?.getD 0

set_option maxHeartbeats 1000000 in
theorem cap_step : ∀ p ∈ List.range 92, ∀ d ∈ List.range (p+1),
    cap (p-d) + min (d*(d-1)/2) (p-d) ≤ cap p := by
  decide +kernel

variable {α : Type*}

theorem edges_bound (r : α → α → Bool) (l : List α) :
    edges r l ≤ l.length.choose 2 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [edges, List.length_cons, Nat.choose_succ_succ l.length 1, Nat.choose_one_right, add_comm]
    exact Nat.add_le_add (List.length_filter_le (r x) l) ih

theorem cap_bound (r : α → α → Bool) (l : List α) (hl : edges r l ≤ 91) :
    triangles r l ≤ cap (edges r l) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [edges] at hl ⊢
    have hs := cap_step _ (List.mem_range.mpr (Nat.lt_succ_of_le hl))
      (l.filter (r x)).length (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_cancel] at hs
    rw [triangles]
    apply le_trans _ hs
    apply Nat.add_le_add (ih (by omega))
    rw [← Nat.choose_two_right]
    exact le_min (edges_bound _ _) (edges_mono _ List.filter_sublist)

end Myers.Payment
