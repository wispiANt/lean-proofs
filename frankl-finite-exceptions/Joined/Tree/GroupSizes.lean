module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

/-- The remainder rows each enlarge a distinct complete group by one. -/
def groupSizes (r q : ℕ) : List ℕ :=
  List.replicate (r % q) (q + 1) ++ List.replicate (r / q - r % q) q

theorem groupSizes_count {r q : ℕ} (hq : 0 < q) (hr : q * q ≤ r) :
    (groupSizes r q).length = r / q := by
  have hmod : r % q ≤ r / q := (Nat.mod_lt _ hq).le.trans
    ((Nat.le_div_iff_mul_le hq).mpr hr)
  simp [groupSizes, Nat.add_sub_of_le hmod]

theorem groupSizes_rows {r q : ℕ} (hq : 0 < q) (hr : q * q ≤ r) :
    (groupSizes r q).sum = r := by
  have hmod : r % q ≤ r / q := (Nat.mod_lt _ hq).le.trans
    ((Nat.le_div_iff_mul_le hq).mpr hr)
  have heq : r % q + (r / q - r % q) = r / q := Nat.add_sub_of_le hmod
  calc
    _ = r % q * (q + 1) + (r / q - r % q) * q := by simp [groupSizes]
    _ = (r % q + (r / q - r % q)) * q + r % q := by ring
    _ = r := by rw [heq, Nat.mul_comm]; exact Nat.div_add_mod r q

theorem groupSizes_mem {r q b : ℕ} (hb : b ∈ groupSizes r q) :
    q ≤ b ∧ b ≤ q + 1 := by
  simp only [groupSizes, List.mem_append, List.mem_replicate] at hb
  omega

/-- Groups are covered by pairs, with a single unpaired row only when the
group size is odd. A third of the rows can be charged to pairs. -/
theorem groupSizes_pairs {r q : ℕ} (hq : 2 ≤ q) (hr : q * q ≤ r) :
    r ≤ 3 * ((groupSizes r q).map (· / 2)).sum := by
  have h : ∀ groups : List ℕ, (∀ b ∈ groups, 2 ≤ b) →
      groups.sum ≤ 3 * (groups.map (· / 2)).sum := by
    intro groups hg
    induction groups with
    | nil => simp
    | cons b bs ih =>
      have hb := hg b (by simp)
      have ht := ih (fun j hj => hg j (List.mem_cons_of_mem b hj))
      simp only [List.sum_cons, List.map_cons]
      omega
  conv_lhs => rw [← groupSizes_rows (by omega : 0 < q) hr]
  exact h _ (fun b hb => hq.trans (groupSizes_mem hb).1)

/-- A split of the list of groups into integer halves has children of
comparable row counts, even when some groups have an extra row. -/
theorem grouped_children_ratio {q n₁ n₂ b₁ b₂ : ℕ} (hq : 2 ≤ q)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (h₁ : n₁ ≤ n₂ + 1) (h₂ : n₂ ≤ n₁ + 1)
    (hb₁ : q * n₁ ≤ b₁ ∧ b₁ ≤ (q + 1) * n₁)
    (hb₂ : q * n₂ ≤ b₂ ∧ b₂ ≤ (q + 1) * n₂) :
    b₁ ≤ 3 * b₂ ∧ b₂ ≤ 3 * b₁ ∧
      5 * b₁ ≤ 4 * (b₁ + b₂) ∧ 5 * b₂ ≤ 4 * (b₁ + b₂) := by
  have hq' : 2 * (q + 1) ≤ 3 * q := by omega
  have H (a b x y : ℕ) (hab : a ≤ 2 * b) (hx : x ≤ (q + 1) * a) (hy : q * b ≤ y) :
      x ≤ 3 * y := calc
    _ ≤ _ := hx
    _ ≤ (q + 1) * (2 * b) := Nat.mul_le_mul_left _ hab
    _ = (2 * (q + 1)) * b := by ring
    _ ≤ (3 * q) * b := Nat.mul_le_mul_right _ hq'
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hy
  have h12 := H _ _ _ _ (by omega) hb₁.2 hb₂.1
  have h21 := H _ _ _ _ (by omega) hb₂.2 hb₁.1
  omega

/-- For a large root, dividing the number of groups into integer halves
uses at most three fifths of the rows in either half. -/
theorem grouped_root_size {q n₁ n₂ b₁ b₂ : ℕ} (hq : 20 ≤ q)
    (hn₁ : 10 ≤ n₁) (hn₂ : 10 ≤ n₂) (h₁ : n₁ ≤ n₂ + 1) (h₂ : n₂ ≤ n₁ + 1)
    (hb₁ : q * n₁ ≤ b₁ ∧ b₁ ≤ (q + 1) * n₁)
    (hb₂ : q * n₂ ≤ b₂ ∧ b₂ ≤ (q + 1) * n₂) :
    5 * b₁ ≤ 3 * (b₁ + b₂) ∧ 5 * b₂ ≤ 3 * (b₁ + b₂) := by
  have hq' : 22 * (q + 1) ≤ 30 * q := by omega
  have H (a b x y : ℕ) (hab : 10 * a ≤ 11 * b)
      (hx : x ≤ (q + 1) * a) (hy : q * b ≤ y) : 2 * x ≤ 3 * y := by
    suffices 20 * x ≤ 30 * y by omega
    calc
      _ ≤ 20 * ((q + 1) * a) := Nat.mul_le_mul_left _ hx
      _ = 2 * (q + 1) * (10 * a) := by ring
      _ ≤ 2 * (q + 1) * (11 * b) := Nat.mul_le_mul_left _ hab
      _ = (22 * (q + 1)) * b := by ring
      _ ≤ (30 * q) * b := Nat.mul_le_mul_right _ hq'
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hy
  have h12 := H _ _ _ _ (by omega) hb₁.2 hb₂.1
  have h21 := H _ _ _ _ (by omega) hb₂.2 hb₁.1
  omega

/-- Across a regular merge, an artificial bottom from either child forces the
greedy sum at or below the parent's bad-pool offset. At the first completed
group the corresponding estimate uses the size of the entire group. -/
theorem artificial_merge_offset {a b L M : ℤ} (ha : 1 ≤ a)
    (hL : 0 ≤ L) (hM : 20 * L ≤ M) (hratio : b ≤ 4 * a) :
    -a * M + b * L ≤ -(a + b) * L := by
  have h := mul_le_mul_of_nonneg_left hM (by omega : 0 ≤ a)
  have h' := mul_le_mul_of_nonneg_right hratio hL
  nlinarith

theorem first_group_artificial_offset {b q L M : ℤ} (hL : 0 ≤ L)
    (hb : b ≤ q + 1) (hq : 1 ≤ q) (hM : M = 4 * q * L) :
    -M + (b - 1) * L ≤ -b * L := by
  have hb' := mul_le_mul_of_nonneg_right (show 2*b - 1 ≤ 4*q by omega) hL
  nlinarith

end WindowTree
