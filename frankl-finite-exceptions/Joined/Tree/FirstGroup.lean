module

public import Joined.Tree.ClippedPartition
public import Joined.Tree.GroupRepair

@[expose] public section

open Finset Window

namespace WindowTree

/-- If a below-group partition uses a bottom row, its total inside size
has lost at least the gap from the upper rank to that bottom. Otherwise
the same rows certify success at the completed group with zero cost. -/
theorem clippedPartition_completed_or_low {n b d low high budget : ℕ} {D : Family n}
    {I P : Row n} (h : clippedPartition D I b d low high P) :
    upperRankRepair D I b d high budget P ∨
      (P ∩ I).card ≤ low + (b - 1) * high := by
  obtain ⟨R, hR, hdis, hpass⟩ := h
  by_cases hD : ∀ i, R i ∈ D
  · left
    refine ⟨R,R,hR,hdis,fun i => ⟨(hpass i).1,(hpass i).2.2.1⟩,hD,?_⟩
    simp
  · right
    push Not at hD
    obtain ⟨i, hi⟩ := hD
    have hl := (hpass i).2.2.2.resolve_right hi
    have hcount : (P ∩ I).card = ∑ j, (R j ∩ I).card := by
      rw [show P ∩ I = univ.biUnion (fun j => R j ∩ I) by
        rw [← hR]
        ext z
        simp only [mem_inter, mem_biUnion, mem_univ, true_and]
        aesop]
      exact card_biUnion (fun j _ k _ hjk => (hdis hjk).mono inter_subset_left inter_subset_left)
    rw [hcount, ← sum_erase_add _ _ (mem_univ i), hl]
    have hs : (∑ j ∈ univ.erase i, (R j ∩ I).card) ≤ (b - 1) * high := by
      calc
        _ ≤ ∑ _j ∈ univ.erase i, high := sum_le_sum fun j _ => (hpass j).2.2.1
        _ = _ := by simp [card_erase_of_mem (mem_univ i)]
    omega

/-- Joining below-group children gives a partition witnessing the parent
clipped test, even if the children's partitions contain bottom rows. -/
theorem clippedPartition_merge {n a b d low high : ℕ} {D : Family n} {I P Q : Row n}
    (hd : Disjoint P Q) (hP : clippedPartition D I a d low high P)
    (hQ : clippedPartition D I b d low high Q) :
    clippedPartition D I (a+b) d low high (P ∪ Q) := by
  obtain ⟨X, hX, hXD, hXT⟩ := hP
  obtain ⟨Y, hY, hYD, hYT⟩ := hQ
  let R : Fin (a+b) → Row n := Fin.addCases X Y
  have hXP (i : Fin a) : X i ⊆ P := by
    intro x hx
    rw [← hX]
    exact mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
  have hYQ (i : Fin b) : Y i ⊆ Q := by
    intro x hx
    rw [← hY]
    exact mem_biUnion.mpr ⟨i, mem_univ _, hx⟩
  refine ⟨R, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.addCases ?_ ?_ i
      · intro j hj
        exact mem_union_left _ (hXP j (by simpa [R] using hj))
      · intro j hj
        exact mem_union_right _ (hYQ j (by simpa [R] using hj))
    · intro hx
      rcases mem_union.mp hx with hp | hq
      · obtain ⟨i, _, hi⟩ := mem_biUnion.mp (hX ▸ hp)
        exact ⟨Fin.castAdd b i, by simpa [R] using hi⟩
      · obtain ⟨i, _, hi⟩ := mem_biUnion.mp (hY ▸ hq)
        exact ⟨Fin.natAdd a i, by simpa [R] using hi⟩
  · intro i j
    refine Fin.addCases ?_ ?_ i
    · intro u
      refine Fin.addCases ?_ ?_ j
      · intro v h
        simpa [R] using hXD (fun he => h (congrArg (Fin.castAdd b) he))
      · intro v _
        simpa [R] using hd.mono (hXP u) (hYQ v)
    · intro u
      refine Fin.addCases ?_ ?_ j
      · intro v _
        simpa [R] using hd.symm.mono (hYQ u) (hXP v)
      · intro v h
        simpa [R] using hYD (fun he => h (congrArg (Fin.natAdd a) he))
  · intro i
    exact Fin.addCases (fun u => by simpa [R] using hXT u)
      (fun v => by simpa [R] using hYT v) i

end WindowTree
