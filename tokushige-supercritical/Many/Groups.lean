module

public import Many.Rank

@[expose] public section

open Finset
namespace EF.Six
abbrev P := PointSet 6
abbrev Fam := Family 6
def safe (A : Fam) := ∀ X ∈ A, ∀ Y ∈ A, ∀ Z ∈ A, (X ∪ Y ∪ Z).card ≤ 5
def two (A : Fam) := ∀ X ∈ A, ∀ Y ∈ A, (X ∪ Y).card ≤ 4
def T : P := {0,1,2}
def cap (A C : Fam) (k : ℕ) := (A ∩ C).card ≤ k
variable {A C D : Fam} {j k : ℕ}

lemma join (h : cap A C j) (g : cap A D k) : cap A (C ∪ D) (j+k) := by
  unfold cap
  rw [inter_union_distrib_left]
  exact (card_union_le _ _).trans (Nat.add_le_add h g)

lemma matchCap (h : safe A) (X Y Z : P) (e : (X ∪ Y ∪ Z).card = 6) :
    cap A {X,Y,Z} 2 := by
  let C : Fam := {X,Y,Z}
  have ne : ¬ C ⊆ A := fun he => by
    have := h X (he (by simp [C])) Y (he (by simp [C])) Z (he (by simp [C]))
    omega
  have lt := card_lt_card (show A ∩ C ⊂ C from
    ⟨inter_subset_right,fun h => ne (h.trans inter_subset_left)⟩)
  have le : C.card ≤ 3 := (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  exact show (A ∩ C).card ≤ 2 by omega

lemma lineCap (h : two A) (C : Fam)
    (e : ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → 4 < (X ∪ Y).card) : cap A C 1 := by
  apply card_le_one.mpr
  intro X hx Y hy
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  obtain ⟨hy,hy'⟩ := mem_inter.mp hy
  exact by_contra fun hn => (e X hx' Y hy' hn).not_ge (h X hx Y hy)

lemma excluded (h : two A) (ht : T ∈ A) (C : Fam)
    (e : ∀ X ∈ C, 4 < (T ∪ X).card) : cap A C 0 := by
  have he : A ∩ C = ∅ := eq_empty_iff_forall_notMem.mpr fun X hx =>
    (e X (mem_inter.mp hx).2).not_ge (h T ht X (mem_inter.mp hx).1)
  simp [cap,he]

lemma counted (h : cap A C j) (e : (univ : P).powersetCard k ⊆ C) :
    (rank A k).card ≤ j := (card_le_card (show rank A k ⊆ A ∩ C from
      subset_inter (filter_subset _ _) ((rank_sub A k).trans e))).trans h

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

lemma pairs (h : safe A) : (rank A 2).card ≤ 10 := by
  apply counted (join (join (join (join
    (matchCap h {5,0} {1,4} {2,3} (by decide))
    (matchCap h {5,1} {2,0} {3,4} (by decide)))
    (matchCap h {5,2} {3,1} {4,0} (by decide)))
    (matchCap h {5,3} {4,2} {0,1} (by decide)))
    (matchCap h {5,4} {0,3} {1,2} (by decide)))
  decide

lemma withTriple (h : safe A) (g : two A) (ht : T ∈ A) :
    (rank A 2).card ≤ 9 ∧ (rank A 3).card ≤ 4 := by
  constructor
  · have hc : cap A {{0,1},{1,2},{0,2}} 3 :=
      (card_le_card inter_subset_right).trans (by decide)
    apply counted (join (join (join (join hc
      (matchCap h {0,3} {1,4} {2,5} (by decide)))
      (matchCap h {0,4} {1,5} {2,3} (by decide)))
      (matchCap h {0,5} {1,3} {2,4} (by decide)))
      (excluded g ht {{3,4},{4,5},{3,5}} (by decide)))
    decide
  · apply counted (join (join (join (join
      (lineCap g {T} (by decide))
      (lineCap g {{1,2,3},{0,2,4},{0,1,5}} (by decide)))
      (lineCap g {{1,2,4},{0,2,5},{0,1,3}} (by decide)))
      (lineCap g {{1,2,5},{0,2,3},{0,1,4}} (by decide)))
      (excluded g ht {{3,4,5},{0,3,4},{0,3,5},{0,4,5},{1,3,4},{1,3,5},
        {1,4,5},{2,3,4},{2,3,5},{2,4,5}} (by decide)))
    decide
end EF.Six
