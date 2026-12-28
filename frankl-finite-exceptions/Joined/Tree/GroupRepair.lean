module

public import Joined.Tree.PoolFailure
public import Joined.Tree.TreeTests

@[expose] public section

open Finset Window

namespace WindowTree

/-- Joining two real passing groups uses the sum of their exchange budgets. -/
theorem upperRankRepair_merge {n a b d upper budget₁ budget₂ : ℕ} {D : Family n}
    {inside P Q : Row n} (hd : Disjoint P Q)
    (hP : upperRankRepair D inside a d upper budget₁ P)
    (hQ : upperRankRepair D inside b d upper budget₂ Q) :
    upperRankRepair D inside (a + b) d upper (budget₁ + budget₂) (P ∪ Q) := by
  obtain ⟨TX, RX, hX, hXD, hXT, hXR, hXB⟩ := hP
  obtain ⟨TY, RY, hY, hYD, hYT, hYR, hYB⟩ := hQ
  let T : Fin (a + b) → Row n := Fin.addCases TX TY
  let R : Fin (a + b) → Row n := Fin.addCases RX RY
  have hTX (i : Fin a) : TX i ⊆ P := by
    intro x hx
    rw [← hX]
    exact mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
  have hTY (i : Fin b) : TY i ⊆ Q := by
    intro x hx
    rw [← hY]
    exact mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
  refine ⟨T, R, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
      revert hi
      refine Fin.addCases ?_ ?_ i
      · intro j hj
        exact mem_union_left _ (hTX j (by simpa [T] using hj))
      · intro j hj
        exact mem_union_right _ (hTY j (by simpa [T] using hj))
    · intro hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨i, _, hi⟩ := mem_biUnion.mp (hX ▸ hx)
        exact mem_biUnion.mpr ⟨Fin.castAdd b i, mem_univ _, by simpa [T] using hi⟩
      · obtain ⟨i, _, hi⟩ := mem_biUnion.mp (hY ▸ hx)
        exact mem_biUnion.mpr ⟨Fin.natAdd a i, mem_univ _, by simpa [T] using hi⟩
  · intro i j
    refine Fin.addCases ?_ ?_ i
    · intro x
      refine Fin.addCases ?_ ?_ j
      · intro y h
        simpa [T] using hXD (fun hxy => h (congrArg (Fin.castAdd b) hxy))
      · intro y _
        simpa [T] using (hd.mono (hTX x) (hTY y))
    · intro x
      refine Fin.addCases ?_ ?_ j
      · intro y _
        simpa [T] using (hd.symm.mono (hTY x) (hTX y))
      · intro y h
        simpa [T] using hYD (fun hxy => h (congrArg (Fin.natAdd a) hxy))
  · intro i
    exact Fin.addCases (fun x => by simpa [T] using hXT x)
      (fun y => by simpa [T] using hYT y) i
  · intro i
    exact Fin.addCases (fun x => by simpa [R] using hXR x)
      (fun y => by simpa [R] using hYR y) i
  · rw [Fin.sum_univ_add]
    simpa [T, R] using add_le_add hXB hYB

/-- Embed the two parts of a row in one ordered ground set. -/
def embedParts {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (X : RowPair m N) : Row n := X.1.map σ ∪ X.2.map τ

private theorem embedParts_disjoint {m N n : ℕ} {σ : Fin m ↪ Fin n} {τ : Fin N ↪ Fin n}
    (h : Disjoint (univ.map σ) (univ.map τ)) (X : RowPair m N) :
    Disjoint (X.1.map σ) (X.2.map τ) :=
  h.mono (map_subset_map.mpr (subset_univ _)) (map_subset_map.mpr (subset_univ _))

/-- At the bad-pool offset, repairable equal-rank rows provide a real
passing certificate for the completed-group test on the ground set. -/
theorem upperRankRepair_of_poolRepairable {m N n b k l upper budget : ℕ} {D : Family n}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (hd : Disjoint (univ.map σ) (univ.map τ))
    {A : Finset (RowPair m N)} {U : RowPair m N} (hupper : k ≤ upper)
    (haccepted : ∀ X ∈ A, embedParts σ τ X ∈ D)
    (hpass : poolRepairable b k l budget A U) :
    upperRankRepair D (univ.map σ) b (k + l) upper budget (embedParts σ τ U) := by
  obtain ⟨XY, hXY, Z, hZ, hcost⟩ := hpass
  obtain ⟨hX, hY⟩ := mem_product.mp hXY
  obtain ⟨hXi, hXu⟩ := mem_filter.mp hX
  obtain ⟨hYi, hYu⟩ := mem_filter.mp hY
  obtain ⟨_, hXc, hXd⟩ := mem_filter.mp hXi
  obtain ⟨_, hYc, hYd⟩ := mem_filter.mp hYi
  let T (i : Fin b) := embedParts σ τ (packedRow XY i)
  let R (i : Fin b) := embedParts σ τ (Z i)
  refine ⟨T, R, ?_, ?_, ?_, fun i => haccepted (Z i) (hZ i).2, ?_⟩
  · change rowUnion XY.1 = U.1 at hXu
    change rowUnion XY.2 = U.2 at hYu
    rw [embedParts, ← hXu, ← hYu]
    ext x
    simp only [T, embedParts, packedRow, rowUnion, mem_biUnion, mem_univ, true_and,
      mem_map, mem_union]
    aesop
  · intro i j hij
    simp only [T, embedParts, packedRow, disjoint_union_left, disjoint_union_right, disjoint_map]
    exact ⟨⟨hXd i j hij, (embedParts_disjoint hd (XY.1 j, XY.2 i)).symm⟩,
      ⟨embedParts_disjoint hd (XY.1 i, XY.2 j), hYd i j hij⟩⟩
  · intro i
    have hc₁ := (mem_powersetCard.mp (hXc i)).2
    have hc₂ := (mem_powersetCard.mp (hYc i)).2
    refine ⟨?_, ?_⟩
    · rw [show T i = (XY.1 i).map σ ∪ (XY.2 i).map τ from rfl,
        card_union_of_disjoint (embedParts_disjoint hd (XY.1 i, XY.2 i)), card_map, card_map, hc₁, hc₂]
    · simp only [T, embedParts, packedRow, union_inter_distrib_right]
      rw [inter_eq_left.mpr (map_subset_map.mpr (subset_univ _)),
        Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left
          (map_subset_map.mpr (subset_univ _))), union_empty, card_map, hc₁]
      exact hupper
  · refine (sum_le_sum fun i _ => ?_).trans hcost
    simp only [T, R, embedParts, rowRepairCost]
    have H : ((packedRow XY i).1.map σ ∪ (packedRow XY i).2.map τ) \
        ((Z i).1.map σ ∪ (Z i).2.map τ) ⊆
        ((packedRow XY i).1 \ (Z i).1).map σ ∪ ((packedRow XY i).2 \ (Z i).2).map τ := by
      rw [Finset.map_sdiff, Finset.map_sdiff]
      grind
    refine (card_le_card H).trans ((card_union_le _ _).trans_eq ?_)
    rw [card_map, card_map]

end WindowTree
