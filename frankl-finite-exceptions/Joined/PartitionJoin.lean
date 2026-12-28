module

public import Joined.PartitionGroundSets
public import Joined.PartitionRepairIteration

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

theorem partition_prepend {V W A B : Finset ℕ} {h k l : ℕ} (hh : 0 < h)
    (hA : A ⊆ V) (ha : A.card = k) (hB : B ⊆ W) (hb : B.card = l)
    (F : Finset ℕ → Finset ℕ → ℝ) (hF : F A B = 0) :
    PartitionSolved (sdiff V A) (sdiff W B) (h-1) k l F → PartitionSolved V W h k l F := by
  obtain ⟨j,rfl⟩ : ∃ j, h = j+1 := ⟨h-1,by omega⟩
  rintro ⟨P,Q,hP,hD,hU,hU'⟩
  refine ⟨Fin.snoc P A, Fin.snoc Q B, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun n => ?_) i
    · simpa only [Fin.snoc_last] using And.intro hA (And.intro ha (And.intro hB (And.intro hb hF)))
    · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hP n
      simp only [Fin.snoc_castSucc]
      exact ⟨h₁.trans sdiff_subset,h₂,h₃.trans sdiff_subset,h₄,h₅⟩
  · intro i j hij
    have hA' (n : Fin _) : Disjoint A (P n) := disjoint_left.mpr fun y hy hp =>
      (mem_sdiff.mp ((hP n).1 hp)).2 hy
    have hB' (n : Fin _) : Disjoint B (Q n) := disjoint_left.mpr fun y hy hq =>
      (mem_sdiff.mp ((hP n).2.2.1 hq)).2 hy
    revert hij
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;> intro hij
    · exact (hij rfl).elim
    · simpa only [Fin.snoc_last,Fin.snoc_castSucc] using And.intro (hA' j) (hB' j)
    · simpa only [Fin.snoc_last,Fin.snoc_castSucc] using And.intro (hA' i).symm (hB' i).symm
    · simpa only [Fin.snoc_castSucc] using hD i j (fun he => hij (congrArg Fin.castSucc he))
  · ext t
    simp only [mem_biUnion, mem_univ, true_and]
    have he : (∃ i, t ∈ P i) ↔ t ∈ sdiff V A := by
      rw [← hU]
      simp
    constructor
    · rintro ⟨i,hi⟩
      refine Fin.lastCases ?_ (fun j => ?_) i hi
      · simpa only [Fin.snoc_last] using fun h => hA h
      · exact fun h => (mem_sdiff.mp (he.mp ⟨j,by simpa only [Fin.snoc_castSucc] using h⟩)).1
    · intro ht
      by_cases ht' : t ∈ A
      · exact ⟨Fin.last _,by simp [ht']⟩
      · obtain ⟨j,hj⟩ := he.mpr (mem_sdiff.mpr ⟨ht,ht'⟩)
        exact ⟨j.castSucc,by simpa only [Fin.snoc_castSucc] using hj⟩
  · ext t
    simp only [mem_biUnion, mem_univ, true_and]
    have he : (∃ i, t ∈ Q i) ↔ t ∈ sdiff W B := by
      rw [← hU']
      simp
    constructor
    · rintro ⟨i,hi⟩
      refine Fin.lastCases ?_ (fun j => ?_) i hi
      · simpa only [Fin.snoc_last] using fun h => hB h
      · exact fun h => (mem_sdiff.mp (he.mp ⟨j,by simpa only [Fin.snoc_castSucc] using h⟩)).1
    · intro ht
      by_cases ht' : t ∈ B
      · exact ⟨Fin.last _,by simp [ht']⟩
      · obtain ⟨j,hj⟩ := he.mpr (mem_sdiff.mpr ⟨ht,ht'⟩)
        exact ⟨j.castSucc,by simpa only [Fin.snoc_castSucc] using hj⟩

end WindowCompare
