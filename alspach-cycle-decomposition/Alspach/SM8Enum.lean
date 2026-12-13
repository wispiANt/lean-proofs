module

public import Alspach.Lists

@[expose] public section

namespace Alspach.SM8

/-- Nonincreasing partitions of `s` with parts in `[3, hi]`. -/
def partitions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, s, _ => if s = 0 then [[]] else []
  | fuel + 1, s, hi => if s = 0 then [[]] else
      (List.range' 3 (min s hi + 1 - 3)).flatMap fun k =>
        (partitions fuel (s - k) k).map (k :: ·)

private theorem mem_partitions (L : List ℕ) (fuel hi : ℕ)
    (hf : L.length ≤ fuel) (hs : L.Pairwise (· ≥ ·))
    (hb : ∀ k ∈ L, 3 ≤ k ∧ k ≤ hi) : L ∈ partitions fuel L.sum hi := by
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
        exact ih f k (by simpa using hf) hp.2 fun j hj => ⟨(hb j (by simp [hj])).1, hp.1 j hj⟩

private theorem length_le_sum (L : List ℕ) (hb : ∀ k ∈ L, 3 ≤ k) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons k L ih =>
    have hk := hb k (by simp)
    have ht := ih (fun j hj => hb j (by simp [hj]))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Enumeration uses only admissibility, with no ancestor restrictions. -/
def admissibleLists (n : ℕ) : List (List ℕ) :=
  let s := n * ((n - 1) / 2)
  partitions s s n

theorem mem_admissibleLists {n : ℕ} {M : List ℕ} (h : IsAdmissible n M) :
    ∃ L ∈ admissibleLists n, L.Perm M := by
  let L := M.mergeSort (· ≥ ·)
  have p : L.Perm M := List.mergeSort_perm _ _
  have hs : L.Pairwise (· ≥ ·) := by
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≥ b))
        (by intro a b c; simp only [decide_eq_true_eq]; omega)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) M)
  have hb : ∀ k ∈ L, 3 ≤ k ∧ k ≤ n := fun k hk => h.1 k (p.mem_iff.1 hk)
  have he := p.sum_eq.trans h.2
  have hf := length_le_sum L (fun k hk => (hb k hk).1)
  exact ⟨L, by simpa only [admissibleLists, he] using mem_partitions L L.sum n hf hs hb, p⟩

end Alspach.SM8
