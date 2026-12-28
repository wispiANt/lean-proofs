module

public import FixedProof.Greedy.Lemma31
public import FixedProof.Definitions

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

/-- The modified test of Lemma 62, with lower and upper clipping thresholds
measured in the same units as the linear score. -/
def Test.scoreClip {n : ℕ} (r m d K L : ℕ) (D : ℝ) (c : Fin n → ℝ)
    (F : Finset (Finset (Fin n))) (hs : Shifted F)
    (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → c i - c j ≤ 1) :
    Test n m d K ((r - 1) * L) L where
  acc l X := Curved.accept (r - 1 : ℝ) D ((l : ℝ) - lin c X) (X ∈ F)
  step l X x y _ _ _ _ acc hx hxm hy hym := by
    have eq : lin c (insert y (X.erase x)) = lin c X - c x + c y := by
      have hy' : y ∉ X.erase x := fun h => hy (mem_of_mem_erase h)
      unfold lin
      rw [sum_insert hy', sum_erase_eq_sub hx, add_comm]
    unfold Curved.accept at acc ⊢
    rw [Int.cast_sub, Int.cast_one, eq]
    have hx' := cross x y hxm hym
    refine ⟨by linarith only [acc.1, hx'], ?_⟩
    rcases acc.2 with h | h
    · exact Or.inl (by linarith only [h, hx'])
    · exact Or.inr (hs X h x y (Fin.lt_def.mpr (hxm.trans_le hym)) hx hy)

/-- The score of a partition, with labels counted once except for the
holes and the labels repeated in its two distinguished rows. -/
theorem designation_score_sum {n r : ℕ} {rep : Finset ℕ} {H R : Finset (Fin n)}
    (c : Fin n → ℝ) (X : ℕ → Finset (Fin n)) (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    (hHR : Disjoint H R)
    (hole : ∀ x ∈ H, ∀ i < r, x ∉ X i)
    (rep_mem : ∀ x ∈ R, ∀ i < r, x ∈ X i ↔ i ∈ rep)
    (once : ∀ x, x ∉ H → x ∉ R → ∃! i, i < r ∧ x ∈ X i) :
    (∑ i ∈ range r, lin c (X i)) = (∑ x, c x) - lin c H + lin c R := by
  classical
  have multiplicity (x : Fin n) :
      ((range r).filter (fun i => x ∈ X i)).card = 1 - (if x ∈ H then 1 else 0) +
        (if x ∈ R then 1 else 0) := by
    by_cases hH : x ∈ H
    · have hR : x ∉ R := fun h => (disjoint_left.mp hHR) hH h
      have e : (range r).filter (fun i => x ∈ X i) = ∅ :=
        filter_eq_empty_iff.mpr fun i hi => hole x hH i (mem_range.mp hi)
      simp [e, hH, hR]
    · by_cases hR : x ∈ R
      · have eq : (range r).filter (fun i => x ∈ X i) = rep := by
          ext i
          simp only [mem_filter, mem_range]
          constructor
          · rintro ⟨hi, hx⟩
            exact (rep_mem x hR i hi).mp hx
          · intro hi
            have h := mem_range.mp (hrep hi)
            exact ⟨h, (rep_mem x hR i h).mpr hi⟩
        simp [eq, hH, hR, hrep2]
      · obtain ⟨i, hi, uniq⟩ := once x hH hR
        have eq : (range r).filter (fun j => x ∈ X j) = {i} := by
          ext j
          simp only [mem_filter, mem_range, mem_singleton]
          exact ⟨fun h => uniq j h, fun h => h.symm ▸ hi⟩
        simp [eq, hH, hR]
  have layer (A : Finset (Fin n)) : lin c A = ∑ x, if x ∈ A then c x else 0 := by
    unfold lin
    rw [← sum_filter]
    rw [show (univ : Finset (Fin n)).filter (fun x => x ∈ A) = A by ext; simp]
  simp_rw [layer]
  rw [sum_comm, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have eq : (∑ i ∈ range r, if x ∈ X i then c x else 0) =
      (((range r).filter (fun i => x ∈ X i)).card : ℝ) * c x := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [eq, multiplicity]
  by_cases hH : x ∈ H <;> by_cases hR : x ∈ R <;> simp [hH, hR] <;> ring

/-- Part (a) of Lemma 62 outside the designation exception, on the exact
test and partition types used by Theorem 57′ and Proposition 60. -/
theorem clipped_no_partition {n m d K L r t : ℕ} {D : ℝ} {c : Fin n → ℝ}
    {F : Finset (Finset (Fin n))} (hr : 3 ≤ r) (ht : 1 ≤ t) (hD : 0 ≤ D)
    (hs : Shifted F) (hf : Feasible r t F) (sum0 : ∑ x, c x = 0)
    (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → c i - c j ≤ 1)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    {H R : Finset (Fin n)} (hH : H.card = t - 1) (hHR : Disjoint H R)
    (good : lin c R - lin c H ≤ D / 2) :
    (Test.scoreClip r m d K L D c F hs cross).NoPartition r rep H R := by
  rintro ⟨X, l, hl, rows, hole, rep_mem, once⟩
  let z := fun i : Fin r => (l i : ℝ) - lin c (X i)
  have hrep₀ : ∃ i < r, i ∈ rep := by
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < rep.card by rw [hrep2]; decide)
    exact ⟨i, mem_range.mp (hrep hi), hi⟩
  have orig : ¬ ∀ i : Fin r, X i ∈ F := by
    intro all
    have exclude := noPartition_ofFamily (m := m) (d := d) (K := K)
      (B := (r - 1) * L) (L := L) hs hf ht hrep₀ hH hHR
    apply exclude
    refine ⟨X, l, hl, ?_, hole, rep_mem, once⟩
    intro i hi
    obtain ⟨lower, upper, card, rank, _⟩ := rows i hi
    exact ⟨lower, upper, card, rank, all ⟨i, hi⟩⟩
  have mass : 1 - D / 2 ≤ ∑ i, z i := by
    have hsum := designation_score_sum c X hrep hrep2 hHR hole rep_mem once
    have rl : (∑ i ∈ range r, (l i : ℝ)) = 1 := by exact_mod_cast hl
    change 1 - D / 2 ≤ ∑ i : Fin r, ((l i : ℝ) - lin c (X i))
    rw [sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i => (l i : ℝ)),
      Fin.sum_univ_eq_sum_range (fun i => lin c (X i)), rl, hsum, sum0]
    linarith only [good]
  have all : ∀ i : Fin r, Curved.accept (r - 1 : ℝ) D (z i) (X i ∈ F) :=
    fun i => (rows i i.isLt).2.2.2.2
  have ⟨i, hi⟩ := not_forall.mp orig
  have low := (all i).2.resolve_right hi
  have rest := sum_le_sum (s := univ.erase i) (fun j _ => (all j).1)
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at rest
  rw [← add_sum_erase _ _ (mem_univ i)] at mass
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith only [mass, low, rest, mul_nonneg (show 0 ≤ (r : ℝ) - 3 / 2 by linarith) hD]

end Last
