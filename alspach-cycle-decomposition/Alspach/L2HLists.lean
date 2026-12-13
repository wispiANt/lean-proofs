module

public import Lean

@[expose] public section

namespace Alspach.L2H

/-- A non-Hamilton part of the ancestor list has at most one length above five. -/
def LongCount (L : List Nat) : Nat := L.countP (fun x => decide (6 ≤ x))

theorem distinguished_length {L : List Nat} (hnonempty : 0 < L.sum)
    (hmin : ∀ x ∈ L, 3 ≤ x) (hone : LongCount L ≤ 1) :
    ∃ k R, L.Perm (k :: R) ∧ ∀ x ∈ R, x = 3 ∨ x = 4 ∨ x = 5 := by
  by_cases hex : ∃ k ∈ L, 6 ≤ k
  · obtain ⟨k, hk, hk6⟩ := hex
    have hp := List.perm_cons_erase hk
    have hc := List.Perm.countP_eq (fun x : Nat => decide (6 ≤ x)) hp
    have hz : (L.erase k).countP (fun x => decide (6 ≤ x)) = 0 := by
      unfold LongCount at hone
      simp [hk6] at hc
      omega
    refine ⟨k, L.erase k, hp, fun x hx => ?_⟩
    have hlo := hmin x (hp.mem_iff.2 (List.mem_cons_of_mem _ hx))
    by_cases hx6 : 6 ≤ x
    · have hpos : 0 < (L.erase k).countP (fun x => decide (6 ≤ x)) :=
        List.countP_pos_iff.2 ⟨x, hx, by simpa using hx6⟩
      omega
    · omega
  · cases L with
    | nil => simp at hnonempty
    | cons k R =>
      refine ⟨k, R, List.Perm.refl _, fun x hx => ?_⟩
      have hx' : x ∈ k :: R := List.mem_cons_of_mem _ hx
      have hlo := hmin x hx'
      have hhi : ¬ 6 ≤ x := fun h => hex ⟨x, hx', h⟩
      omega

/-- Upper bound for the entries left after counting triangles, squares and pentagons. -/
private theorem sum_bound {B : Nat} {L : List Nat} (hr : ∀ x ∈ L, 3 ≤ x ∧ x ≤ B) :
    L.sum ≤ 3 * L.count 3 + 4 * L.count 4 + 5 * L.count 5 + B * LongCount L := by
  induction L with
  | nil => simp [LongCount]
  | cons x L ih =>
    have h := hr x List.mem_cons_self
    have hi := ih (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    unfold LongCount at hi ⊢
    rcases (show x = 3 ∨ x = 4 ∨ x = 5 ∨ 6 ≤ x by omega) with rfl | rfl | rfl | hx
    · simpa [List.count_cons, List.countP_cons] using (show
        3 + L.sum ≤ 3 * (L.count 3 + 1) + 4 * L.count 4 + 5 * L.count 5 +
          B * L.countP (fun x => decide (6 ≤ x)) by omega)
    · simpa [List.count_cons, List.countP_cons] using (show
        4 + L.sum ≤ 3 * L.count 3 + 4 * (L.count 4 + 1) + 5 * L.count 5 +
          B * L.countP (fun x => decide (6 ≤ x)) by omega)
    · simpa [List.count_cons, List.countP_cons] using (show
        5 + L.sum ≤ 3 * L.count 3 + 4 * L.count 4 + 5 * (L.count 5 + 1) +
          B * L.countP (fun x => decide (6 ≤ x)) by omega)
    · have h3 : x ≠ 3 := by omega
      have h4 : x ≠ 4 := by omega
      have h5 : x ≠ 5 := by omega
      simp [hx, h3, h4, h5, Nat.mul_add] <;> omega

private theorem extract_blocks {L : List Nat} {a b : Nat}
    (ha : a ≤ L.count 3) (hb : b ≤ L.count 4) :
    ∃ R, L.Perm ((List.replicate a 3 ++ List.replicate b 4) ++ R) := by
  obtain ⟨T, hT⟩ := (List.replicate_sublist_iff.2 ha).exists_perm_append
  have hc := hT.count_eq (a := 4)
  simp [List.count_replicate] at hc
  obtain ⟨R, hR⟩ := (List.replicate_sublist_iff.2 (show b ≤ T.count 4 by omega)).exists_perm_append
  exact ⟨R, by simpa [List.append_assoc] using hT.trans (hR.append_left _)⟩

/-- The numerical split needed for all three exceptional orders in Lemma 11.
Neither the presence of a long cycle nor the case of fewer than n triangles is excluded. -/
theorem exception_partition {n : Nat} (hn : n = 25 ∨ n = 26 ∨ n = 31) {L : List Nat}
    (hr : ∀ x ∈ L, 3 ≤ x ∧ x < n) (hone : LongCount L ≤ 1)
    (h5 : L.count 5 ≤ 2) (hs : L.sum = 7*n) :
    ∃ A B : List Nat, L.Perm (A ++ B) ∧ A.sum = 3*n ∧ B.sum = 4*n := by
  by_cases h3 : n ≤ L.count 3
  · obtain ⟨B, hp⟩ := (List.replicate_sublist_iff.2 h3).exists_perm_append
    have he := hp.sum_nat
    rw [List.sum_append, List.sum_replicate_nat] at he
    exact ⟨_, B, hp, by rw [List.sum_replicate_nat]; omega, by omega⟩
  by_cases h4 : n ≤ L.count 4
  · obtain ⟨A, hp⟩ := (List.replicate_sublist_iff.2 h4).exists_perm_append
    have he := hp.sum_nat
    rw [List.sum_append, List.sum_replicate_nat] at he
    exact ⟨A, _, hp.trans List.perm_append_comm, by omega, by rw [List.sum_replicate_nat]; omega⟩
  have hbound := sum_bound (B := n - 1) (L := L) (fun x hx => by have := hr x hx; omega)
  have hlong : (n-1) * LongCount L ≤ n-1 := by
    simpa using Nat.mul_le_mul_left (n-1) hone
  have finish (a b : Nat) (ha : a ≤ L.count 3) (hb : b ≤ L.count 4) (hab : 3*a + 4*b = 3*n) :
      ∃ A B : List Nat, L.Perm (A ++ B) ∧ A.sum = 3*n ∧ B.sum = 4*n := by
    obtain ⟨B, hp⟩ := extract_blocks ha hb
    have he := hp.sum_nat
    simp only [List.sum_append, List.sum_replicate_nat] at he
    refine ⟨_, B, hp, ?_, by omega⟩
    simp only [List.sum_append, List.sum_replicate_nat]
    omega
  rcases hn with rfl | rfl | rfl
  · exact finish 1 18 (by omega) (by omega) (by decide)
  · exact finish 2 18 (by omega) (by omega) (by decide)
  · exact finish 3 21 (by omega) (by omega) (by decide)

theorem all_triangles {L : List Nat} (h : L.count 3 = L.length) :
    L = List.replicate (L.count 3) 3 := (List.replicate_count_eq_of_count_eq_length h).symm

theorem triangles_one_five {L : List Nat} (h5 : L.count 5 = 1) (hc : L.count 3 + 1 = L.length) :
    L.Perm (List.replicate (L.count 3) 3 ++ [5]) := by
  have hm : 5 ∈ L := List.count_pos_iff.1 (by omega)
  have hp := List.perm_cons_erase hm
  have he := hp.length_eq
  simp only [List.length_cons] at he
  have eq3 : (L.erase 5).count 3 = L.count 3 := List.count_erase_of_ne (by decide)
  have eqL : (L.erase 5).count 3 = (L.erase 5).length := by omega
  have hz := all_triangles eqL
  rw [eq3] at hz
  exact (hp.trans (List.perm_append_singleton _ _).symm).trans (List.Perm.of_eq (by rw [hz]))

theorem two_length_perm {n : Nat} (hn : 3 < n) {M : List Nat}
    (h : ∀ x ∈ M, x = 3 ∨ x = n) :
    M.Perm (List.replicate (M.count 3) 3 ++ List.replicate (M.count n) n) := by
  apply List.perm_iff_count.2
  intro x
  by_cases h3 : x = 3
  · subst x; simp [List.count_replicate, show n ≠ 3 by omega]
  by_cases hN : x = n
  · subst x; simp [List.count_replicate, show 3 ≠ n by omega]
  have hz : M.count x = 0 := List.count_eq_zero.2 (fun hx => (h x hx).elim h3 hN)
  simp [List.count_replicate, hz, Ne.symm h3, Ne.symm hN]

end Alspach.L2H
