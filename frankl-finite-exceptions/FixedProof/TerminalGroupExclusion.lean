module

public import FixedProof.GroupScoreLedger
public import FixedProof.OrderTest
public import FixedProof.ModifiedTest

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

set_option maxHeartbeats 800000 in
/-- The accepted terminal row and two accepted groups with total
offset one require a large designation score. The groups can
overlap outside, and may leave unused inside labels. -/
theorem score_clip_terminal_groups {r n m d K L t a a' : ℕ}
    {D : ℝ} {F : Finset (Finset (Fin n))} {c : Fin n → ℝ}
    (hr : 3 ≤ r) (hD : 0 ≤ D) (hs : Shifted F) (hf : Feasible r t F)
    (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → c i - c j ≤ 1)
    (groups : a + a' = r - 3)
    {j z z' : ℤ} (offset : j + z + z' = 1)
    (X Y P Q P' Q' : Finset (Fin n))
    (sizes : (P.card : ℤ) = ((a : ℤ) + 1) * K + z ∧
      (Q.card : ℤ) = ((a : ℤ) + 1) * ((d : ℤ) - K) - z ∧
      (P'.card : ℤ) = ((a' : ℤ) + 1) * K + z' ∧
      (Q'.card : ℤ) = ((a' : ℤ) + 1) * ((d : ℤ) - K) - z')
    (union : ((X ∪ Y) ∪ (P ∪ Q) ∪ (P' ∪ Q')).card + t > n)
    (bias : lin c X + lin c Y + (lin c P + lin c Q) + (lin c P' + lin c Q') ≤ D / 2) :
    let f := Test.scoreClip r m d K L D c F hs cross
    f.onOrders j X Y →
    ¬ (G f.onOrders K ((d : ℤ) - K) a z P Q ∧
       G f.onOrders K ((d : ℤ) - K) a' z' P' Q') := by
  intro f ht ⟨ha, ha'⟩
  obtain ⟨l, A, B, ls, aU, bU, aS, bS, rows⟩ :=
    G_rows_score c K ((d : ℤ) - K) a z P Q ha sizes.1 sizes.2.1
  obtain ⟨l', A', B', ls', aU', bU', aS', bS', rows'⟩ :=
    G_rows_score c K ((d : ℤ) - K) a' z' P' Q' ha' sizes.2.2.1 sizes.2.2.2
  let ι := Fin (a + 1) ⊕ (Fin (a' + 1) ⊕ Fin 1)
  have card : Fintype.card (Fin r) = Fintype.card ι := by
    dsimp [ι]
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let e := Fintype.equivOfCardEq card
  let rank : ι → ℤ := Sum.elim l (Sum.elim l' (fun _ => j))
  let first : ι → Finset (Fin n) := Sum.elim A (Sum.elim A' (fun _ => X))
  let second : ι → Finset (Fin n) := Sum.elim B (Sum.elim B' (fun _ => Y))
  have accepts (i : ι) : f.onOrders (rank i) (first i) (second i) := by
    rcases i with i | i
    · exact (rows i).2.2.1
    · rcases i with i | i
      · exact (rows' i).2.2.1
      · exact ht
  have rankSum : ∑ i : ι, rank i = 1 := by
    simp only [ι, Fintype.sum_sum_type, rank, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one, ls, ls']
    omega
  have high (i : ι) : rank i ≤ L := by
    apply le_of_not_gt
    intro gt
    exact f.onOrders_nest.top _ _ _ gt (accepts i)
  have low (i : ι) : -(((r - 1) * L : ℕ) : ℤ) < rank i := by
    have highSum := sum_le_sum (s := univ.erase i) (fun k _ => high k)
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, ← card, Fintype.card_fin] at highSum
    have rankSplit := (add_sum_erase univ rank (mem_univ i)).trans rankSum
    rw [Nat.cast_mul]
    linarith only [highSum, rankSplit]
  have proper (i : ι) : first i ⊆ IU n m ∧ second i ⊆ OV n m ∧
      Curved.accept (r - 1 : ℝ) D ((rank i : ℝ) - lin c (first i ∪ second i))
        (first i ∪ second i ∈ F) := by
    rcases accepts i with h | h
    · exact (not_le_of_gt (low i) h).elim
    · exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.2⟩
  have unionEq : univ.biUnion (fun i : Fin r => first (e i) ∪ second (e i)) =
      (X ∪ Y) ∪ (P ∪ Q) ∪ (P' ∪ Q') := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_union]
    have ex : (∃ i : Fin r, x ∈ first (e i) ∨ x ∈ second (e i)) ↔
        (∃ i : ι, x ∈ first i ∨ x ∈ second i) :=
      ⟨fun ⟨i, p⟩ => ⟨e i, p⟩, fun ⟨i, p⟩ => ⟨e.symm i, by simpa only [Equiv.apply_symm_apply]⟩⟩
    rw [ex]
    simp only [ι, Sum.exists, first, second, Sum.elim_inl, Sum.elim_inr, exists_const]
    have e1 : (∃ i, x ∈ A i) ↔ x ∈ P := by rw [← aU]; simp
    have e2 : (∃ i, x ∈ B i) ↔ x ∈ Q := by rw [← bU]; simp
    have e3 : (∃ i, x ∈ A' i) ↔ x ∈ P' := by rw [← aU']; simp
    have e4 : (∃ i, x ∈ B' i) ↔ x ∈ Q' := by rw [← bU']; simp
    simp only [exists_or, e1, e2, e3, e4]
    simp only [or_assoc, or_left_comm, or_comm]
  have bad : ¬ ∀ i : Fin r, first (e i) ∪ second (e i) ∈ F := by
    intro all
    have le := hf (fun i => first (e i) ∪ second (e i)) all
    rw [unionEq] at le
    exact (not_le_of_gt union) le
  let g (i : Fin r) := (rank (e i) : ℝ) - lin c (first (e i) ∪ second (e i))
  obtain ⟨i, hi⟩ := not_forall.mp bad
  have forced := ((proper (e i)).2.2).2.resolve_right hi
  have rest := sum_le_sum (s := univ.erase i) (fun k _ => ((proper (e k)).2.2).1)
  change (∑ k ∈ univ.erase i, g k) ≤ ∑ k ∈ univ.erase i, D at rest
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at rest
  have budget : 1 - D / 2 ≤ ∑ i, g i := by
    have split (i : ι) : lin c (first i ∪ second i) = lin c (first i) + lin c (second i) := by
      unfold lin
      exact sum_union (disjoint_left.mpr fun x hx hy =>
        (mem_compl.mp ((proper i).2.1 hy)) ((proper i).1 hx))
    dsimp only [g]
    simp_rw [split]
    let G : ι → ℝ := fun i => (rank i : ℝ) - (lin c (first i) + lin c (second i))
    change _ ≤ ∑ i, G (e i)
    rw [Fintype.sum_equiv e (fun i => G (e i)) G (fun _ => rfl)]
    dsimp only [G]
    rw [sum_sub_distrib, sum_add_distrib]
    have hcast : (∑ i : ι, (rank i : ℝ)) = 1 := by exact_mod_cast rankSum
    rw [hcast]
    simp only [ι, Fintype.sum_sum_type, first, second, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one]
    unfold lin at bias ⊢
    rw [aS, aS', bS, bS']
    linarith only [bias]
  have hsum : (∑ k, g k) = g i + ∑ k ∈ univ.erase i, g k :=
    (add_sum_erase univ g (mem_univ i)).symm
  have rr : (3 : ℝ) ≤ r := by exact_mod_cast hr
  change g i < -2 * ((r : ℝ) - 1) * D at forced
  nlinarith only [budget, forced, rest, hsum, mul_nonneg (show 0 ≤ (r : ℝ) - 3 / 2 by linarith) hD]

end Last
