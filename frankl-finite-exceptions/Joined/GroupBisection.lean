module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.TakeDrop
public import Joined.GroupSizes

@[expose] public section

namespace Window.Pairs

/-- The row counts of a bisection tree in §31.1. The leaves are in
their original order. An internal node splits its list at the midpoint,
and both child row counts are at most four times the other. -/
inductive GroupBisection : List ℕ → Prop
  | leaf (b : ℕ) : GroupBisection [b]
  | join (left right : List ℕ) :
      GroupBisection left → GroupBisection right →
      left.length ≤ right.length → right.length ≤ left.length + 1 →
      left.sum ≤ 4 * right.sum → right.sum ≤ 4 * left.sum →
      GroupBisection (left ++ right)

private theorem grouped_row_count (q : ℕ) (bs : List ℕ)
    (hsize : ∀ b ∈ bs, q ≤ b ∧ b ≤ q + 2) :
    bs.length * q ≤ bs.sum ∧ bs.sum ≤ bs.length * (q + 2) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hlo, hhi⟩ := hsize b (by simp)
    obtain ⟨hls, hrs⟩ := ih (fun u hu => hsize u (by simp [hu]))
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Bisection of the completed-group list. With q = 2 the same
construction bisects any ordered list of pair and triple leaves. -/
theorem artificial_group_bisection (q : ℕ) (hq : 2 ≤ q) (bs : List ℕ)
    (hne : bs ≠ []) (hsize : ∀ b ∈ bs, q ≤ b ∧ b ≤ q + 2) :
    GroupBisection bs := by
  generalize hlen : bs.length = n
  induction n using Nat.strong_induction_on generalizing bs with
  | ind n ih =>
    cases bs with
    | nil => exact False.elim (hne rfl)
    | cons b rest =>
      cases rest with
      | nil => exact GroupBisection.leaf b
      | cons c rest =>
        let bs := b :: c :: rest
        let k := bs.length / 2
        let left := bs.take k
        let right := bs.drop k
        have hn : 2 ≤ bs.length := by simp [bs]
        have hl : left.length = k := by
          simp only [left, List.length_take]
          exact min_eq_left (Nat.div_le_self _ _)
        have hr : right.length = bs.length - k := List.length_drop
        have hkl : 0 < k := by dsimp [k]; omega
        have hkr : k < bs.length := by dsimp [k]; omega
        have hlne : left ≠ [] := by
          intro he
          simp [he] at hl
          omega
        have hrne : right ≠ [] := by
          intro he
          simp [he] at hr
          omega
        have hsplit₁ : left.length ≤ right.length := by
          rw [hl, hr]
          dsimp [k]
          omega
        have hsplit₂ : right.length ≤ left.length + 1 := by
          rw [hl, hr]
          dsimp [k]
          omega
        have hls : ∀ u ∈ left, q ≤ u ∧ u ≤ q + 2 :=
          fun u hu => hsize u (List.mem_of_mem_take hu)
        have hrs : ∀ u ∈ right, q ≤ u ∧ u ≤ q + 2 :=
          fun u hu => hsize u (List.mem_of_mem_drop hu)
        have hL : left.length < bs.length := by rw [hl]; exact hkr
        have hR : right.length < bs.length := by omega
        have hlen' : bs.length = n := hlen
        have hratio := artificial_child_ratio q left.length right.length left.sum right.sum hq
          (by omega) (by omega)
          (by simpa only [Nat.mul_comm] using (grouped_row_count q left hls).1)
          (by simpa only [Nat.mul_comm] using (grouped_row_count q right hrs).1)
          (by simpa only [Nat.mul_comm] using (grouped_row_count q left hls).2)
          (by simpa only [Nat.mul_comm] using (grouped_row_count q right hrs).2)
        have htree := GroupBisection.join left right
          (ih left.length (hlen' ▸ hL) left hlne hls rfl)
          (ih right.length (hlen' ▸ hR) right hrne hrs rfl)
          hsplit₁ hsplit₂ (by omega) (by omega)
        simpa only [left, right, List.take_append_drop] using htree

/-- Partition the row count of one initial group into pair leaves
and a single triple precisely when the group size is odd. -/
theorem artificial_group_pair_leaves (b : ℕ) (hb : 2 ≤ b) :
    ∃ leaves : List ℕ, leaves.sum = b ∧
      (∀ u ∈ leaves, u = 2 ∨ u = 3) ∧
      leaves.count 3 = b % 2 ∧ GroupBisection leaves := by
  by_cases he : b % 2 = 0
  · let leaves := List.replicate (b / 2) 2
    have hsum : leaves.sum = b := by
      rw [show leaves = List.replicate (b / 2) 2 by rfl, List.sum_replicate, Nat.nsmul_eq_mul]
      omega
    have hleaf : ∀ u ∈ leaves, u = 2 ∨ u = 3 := by
      intro u hu
      exact Or.inl (List.eq_of_mem_replicate hu)
    refine ⟨leaves, hsum, hleaf, ?_, ?_⟩
    · simp [leaves, he, List.count_replicate]
    · apply artificial_group_bisection 2 (by decide) leaves
      · intro h
        simp [h] at hsum
        omega
      · intro u hu
        rcases hleaf u hu with rfl | rfl <;> decide
  · let leaves := 3 :: List.replicate ((b - 3) / 2) 2
    have hsum : leaves.sum = b := by
      simp only [leaves, List.sum_cons, List.sum_replicate, Nat.nsmul_eq_mul]
      omega
    have hleaf : ∀ u ∈ leaves, u = 2 ∨ u = 3 := by
      intro u hu
      rcases List.mem_cons.mp hu with h | h
      · exact Or.inr h
      · exact Or.inl (List.eq_of_mem_replicate h)
    refine ⟨leaves, hsum, hleaf, ?_, ?_⟩
    · have hodd : b % 2 = 1 := by omega
      simp [leaves, List.count_replicate, hodd]
    · apply artificial_group_bisection 2 (by decide) leaves (by simp [leaves])
      intro u hu
      rcases hleaf u hu with rfl | rfl <;> decide

/-- The initial group counts of §31.1 admit both bisection levels.
There is one odd group exactly when the total row count is odd. -/
theorem artificial_row_grouping (r q : ℕ) (hq : 2 ≤ q) (he : q % 2 = 0)
    (hr : q ≤ r / q) :
    ∃ groups : List ℕ, groups.sum = r ∧ groups.length = r / q ∧
      groups.count (q + 1) = r % 2 ∧ GroupBisection groups ∧
      (∀ b ∈ groups, b = q ∨ b = q + 1 ∨ b = q + 2) ∧
      (∀ b ∈ groups, ∃ leaves : List ℕ, leaves.sum = b ∧
        (∀ u ∈ leaves, u = 2 ∨ u = 3) ∧
        leaves.count 3 = b % 2 ∧ GroupBisection leaves) := by
  obtain ⟨a, b, c, hc, hn, hsum⟩ := artificial_group_sizes r q hq he hr
  let groups := List.replicate a q ++ List.replicate b (q + 2) ++ List.replicate c (q + 1)
  have hcard : groups.length = r / q := by
    simpa only [groups, List.length_append, List.length_replicate] using hn
  have htype (v : ℕ) (hv : v ∈ groups) : v = q ∨ v = q + 1 ∨ v = q + 2 := by
    rcases List.mem_append.mp hv with h | h
    · rcases List.mem_append.mp h with ha | hb
      · exact Or.inl (List.eq_of_mem_replicate ha)
      · exact Or.inr (Or.inr (List.eq_of_mem_replicate hb))
    · exact Or.inr (Or.inl (List.eq_of_mem_replicate h))
  refine ⟨groups, ?_, hcard, ?_, ?_, htype, ?_⟩
  · simpa only [groups, List.sum_append, List.sum_replicate, Nat.nsmul_eq_mul] using hsum.symm
  · have h₁ : q + 1 ≠ q := by omega
    have h₂ : q + 1 ≠ q + 2 := by omega
    simpa [groups, List.count_replicate, h₁, h₂, Ne.symm h₁, Ne.symm h₂] using hc
  · apply artificial_group_bisection q hq groups
    · intro h
      simp [h] at hcard
      omega
    · intro v hv
      rcases htype v hv with rfl | rfl | rfl <;> omega
  · intro v hv
    exact artificial_group_pair_leaves v (by rcases htype v hv with rfl | rfl | rfl <;> omega)

end Window.Pairs
