module

public import Alspach.Lists

@[expose] public section

namespace Alspach.B14

def mid (n k : ℕ) : Bool := decide (6 ≤ k ∧ k + 1 ≤ n)

def nextHi (n k : ℕ) : ℕ := if mid n k then 5 else k

/-- Descending partitions with positive parts at least 3, and at most one middle
length on each path: after taking one, the upper bound drops to 5. -/
def partitions (n : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, s, _ => if s = 0 then [[]] else []
  | fuel + 1, s, hi => if s = 0 then [[]] else
      (List.range' 3 (min s hi + 1 - 3)).flatMap fun k =>
        (partitions n fuel (s - k) (nextHi n k)).map (k :: ·)

private theorem mem_partitions (n : ℕ) (L : List ℕ) (fuel hi : ℕ)
    (hf : L.length ≤ fuel) (hs : L.Pairwise (· ≥ ·))
    (hb : ∀ k ∈ L, 3 ≤ k ∧ k ≤ hi) (hm : L.countP (mid n) ≤ 1) :
    L ∈ partitions n fuel L.sum hi := by
  induction L generalizing fuel hi with
  | nil => cases fuel <;> simp [partitions]
  | cons k L ih =>
    have hk := hb k (by simp)
    have hp := List.pairwise_cons.1 hs
    cases fuel with
    | zero => simp at hf
    | succ f =>
      have hne : k + L.sum ≠ 0 := by omega
      simp only [partitions, List.sum_cons, hne, ite_false, List.mem_flatMap, List.mem_map]
      refine ⟨k, ?_, L, ?_, rfl⟩
      · simp only [List.mem_range'_1]
        have : k < min (k + L.sum) hi + 1 := by omega
        omega
      · rw [show k + L.sum - k = L.sum by omega]
        have ht : L.countP (mid n) ≤ 1 := by
          cases hc : mid n k
          · rwa [List.countP_cons_of_neg (by simp [hc])] at hm
          · rw [List.countP_cons_of_pos hc] at hm
            omega
        refine ih f _ (by simpa using hf) hp.2 (fun j hj => ⟨(hb j (by simp [hj])).1, ?_⟩) ht
        have hjk := hp.1 j hj
        cases hc : mid n k with
        | false => simpa [nextHi, hc] using hjk
        | true =>
          have hz : L.countP (mid n) = 0 := by
            rw [List.countP_cons_of_pos hc] at hm
            omega
          have hn := List.countP_eq_zero.1 hz j hj
          rw [nextHi, if_pos hc]
          simp [mid] at hc hn
          omega

private theorem sum_ge_length {L : List ℕ} (hb : ∀ k ∈ L, 3 ≤ k) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons k L ih =>
    have hk := hb k (by simp)
    have ht := ih (fun j hj => hb j (by simp [hj]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem ancestor_perm {n : ℕ} {L M : List ℕ} (p : L.Perm M)
    (h : IsAncestor n M) : IsAncestor n L := by
  rcases h with ⟨⟨hb, ht⟩, hr⟩
  refine ⟨⟨fun k hk => hb k (p.mem_iff.1 hk), p.sum_eq.trans ht⟩, ?_⟩
  simpa only [nu, nuMid, p.count_eq, p.countP_eq] using hr

/-- The enumerated descending representatives of ancestor lists. -/
def ancestorLists (n : ℕ) : List (List ℕ) :=
  let s := n * ((n - 1) / 2)
  (partitions n s s n).filter (fun L => decide (IsAncestor n L))

/-- Every ancestor list is a permutation of a representative in the enumeration. -/
theorem mem_ancestorLists {n : ℕ} {M : List ℕ} (h : IsAncestor n M) :
    ∃ L ∈ ancestorLists n, L.Perm M := by
  let L := M.mergeSort (· ≥ ·)
  have p : L.Perm M := List.mergeSort_perm _ _
  have hs : L.Pairwise (· ≥ ·) := by
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≥ b))
        (by intro a b c; simp only [decide_eq_true_eq]; omega)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) M)
  have ha := ancestor_perm p h
  refine ⟨L, List.mem_filter.2 ⟨?_, decide_eq_true ha⟩, p⟩
  have hb := ha.1.1
  have he := ha.1.2
  have hf := sum_ge_length (fun k hk => (hb k hk).1)
  have hp := mem_partitions n L L.sum n hf hs hb ha.2.1
  simpa only [he] using hp


/-- The first-entry blocks of the order-14 enumeration. -/
def ancestorGroup14 (k : ℕ) : List (List ℕ) :=
  ((partitions 14 83 (84 - k) (nextHi 14 k)).map (k :: ·)).filter
    (fun L => decide (IsAncestor 14 L))

theorem ancestorLists14_eq : ancestorLists 14 =
    (List.range' 3 12).flatMap ancestorGroup14 := by
  change ((List.range' 3 12).flatMap fun k =>
    (partitions 14 83 (84 - k) (nextHi 14 k)).map (k :: ·)).filter
      (fun L => decide (IsAncestor 14 L)) = _
  rw [List.filter_flatMap]
  rfl

end Alspach.B14
