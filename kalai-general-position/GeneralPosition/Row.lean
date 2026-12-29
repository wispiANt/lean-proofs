module

public import GeneralPosition.Pairs

@[expose] public section

open Finset Module
namespace Cascade
noncomputable section
variable {d : ℕ} {X : Finset (Point d)} {x : Point d} {S A : Finset (Point d)}

structure Row (X : Finset (Point d)) (x : Point d) (S : Finset (Point d))
    extends Chart x S where
  gp : GeneralPosition X
  sub : S ⊆ X
  supp : Support x ↑S

namespace Row
variable (R : Row X x S)

abbrev Q (S : Finset (Point d)) := Point d ⧸ vectorSpan ℝ (S : Set (Point d))

def project (x : Point d) (S : Finset (Point d)) (y : Point d) : Q S :=
  (vectorSpan ℝ (S : Set (Point d))).mkQ (y-x)

def Input (x : Point d) (S A : Finset (Point d)) :=
  Circuit (project x S) A

include R in
theorem uniform : UniformRow (project x S) (X \ S) := by
  intro A ha hc
  apply R.supp.offRow R.gp (coe_subset.mpr R.sub)
  · exact coe_subset.mpr (ha.trans sdiff_subset)
  · exact Set.disjoint_left.mpr (fun y hy hy' => (mem_sdiff.mp (ha hy')).2 hy)
  rw [Set.ncard_coe_finset,← R.supp.rank]
  exact hc

include R in
theorem size : S.card + rowRank (S : Set (Point d)) = d+1 := by
  have hl := (vectorSpan ℝ (S : Set (Point d))).finrank_le
  rw [show finrank ℝ (Point d) = d by simp [Point]] at hl
  have he := R.supp.size
  rw [Set.ncard_coe_finset] at he
  rw [rowRank,Set.ncard_coe_finset]
  omega

structure Change (A : Finset (Point d)) where
  sub : A ⊆ X \ S
  size : A.card = rowRank (S : Set (Point d))+1
  u : Point d → ℝ
  pos : ∀ y ∈ A, 0 < u y
  rel : ∑ y ∈ A, u y • project x S y = 0
  M : ℝ
  positive : 0 < M
  upper : ∀ i ∈ S, R.load A u i ≤ M
  hit : ∃ i ∈ S, R.load A u i = M

theorem change_exists (ha : A ⊆ X \ S) (hc : Input x S A) : Nonempty (R.Change A) := by
  obtain ⟨hs,u,hp,he⟩ := hc
  obtain ⟨M,hm,hle,hmax⟩ := R.max_load (A := A)
    (card_pos.mp (by omega)) hp he
  rw [R.supp.rank] at hs
  exact ⟨ha,hs,u,hp,he,M,hm,hle,hmax⟩

namespace Change
variable {R} (E : R.Change A)

def drop := R.drops A E.u E.M
def endpoint := R.next A E.u E.M

theorem inside : E.drop ⊆ S := filter_subset _ _

theorem disjoint (E : R.Change A) : Disjoint S A :=
  disjoint_left.mpr fun _ hi ha => (mem_sdiff.mp (E.sub ha)).2 hi

theorem valid : Support x ↑E.endpoint :=
  R.other_support R.gp R.sub (E.sub.trans sdiff_subset) E.disjoint
    (by have := R.size; have := E.size; omega) E.pos E.rel E.positive E.upper E.hit

theorem subset : E.endpoint ⊆ X :=
  union_subset (sdiff_subset.trans R.sub) (E.sub.trans sdiff_subset)

theorem union : S ∪ E.endpoint = S ∪ A := by
  change S ∪ ((S \ E.drop) ∪ A) = _
  rw [← union_assoc,union_eq_left.mpr sdiff_subset]

theorem union_size : (S ∪ E.endpoint).card = d+2 := by
  rw [E.union,card_union_of_disjoint E.disjoint,E.size]
  have := R.size
  omega

theorem diff : S \ E.endpoint = E.drop := by
  change S \ ((S \ E.drop) ∪ A) = _
  ext i
  simp only [mem_sdiff,mem_union]
  have hi : i ∈ E.drop → i ∈ S := fun h => E.inside h
  have ha : i ∈ S → i ∈ A → False := fun h => disjoint_left.mp E.disjoint h
  tauto

theorem tied {i j} (hi : i ∈ E.drop) (hj : j ∈ E.drop) :
    R.profile X i = R.profile X j :=
  R.toChart.tied R.supp E.valid R.gp R.sub E.subset E.union_size
    (by rwa [E.diff]) (by rwa [E.diff])

theorem drop_size : E.drop.card = rowRank (E.endpoint : Set (Point d)) + 1 := by
  have hh := card_union_add_card_inter S E.endpoint
  rw [E.union_size] at hh
  have he : E.drop.card + (S ∩ E.endpoint).card = S.card := by
    rw [← E.diff,card_sdiff_add_card_inter]
  rw [rowRank,Set.ncard_coe_finset]
  have hl := E.valid.size
  rw [Set.ncard_coe_finset] at hl
  have hm := (vectorSpan ℝ (E.endpoint : Set (Point d))).finrank_le
  rw [show finrank ℝ (Point d) = d by simp [Point]] at hm
  omega

theorem outside : E.endpoint \ S = A := by
  change ((S \ E.drop) ∪ A) \ S = A
  ext i
  have ha : i ∈ S → i ∈ A → False := fun h => disjoint_left.mp E.disjoint h
  simp only [mem_sdiff,mem_union]
  tauto

theorem separate {B : Finset (Point d)} (F : R.Change B)
    (h : (A ∪ B).card ≤ rowRank (S : Set (Point d))+2)
    {i j} (hi : i ∈ E.drop) (hj : j ∈ E.drop)
    (hi' : i ∈ F.drop) (hj' : j ∈ F.drop) (hne : i ≠ j) : A = B := by
  by_contra hn
  have he : (E.endpoint : Set (Point d)) ≠ (F.endpoint : Set (Point d)) := by
    intro he
    exact hn (by rw [← E.outside,← F.outside,coe_injective he])
  have hl := E.valid.union_large F.valid R.gp (coe_subset.mpr E.subset)
    (coe_subset.mpr F.subset) he
  rw [← coe_union,Set.ncard_coe_finset] at hl
  have hsub : E.endpoint ∪ F.endpoint ⊆ (S \ {i,j}) ∪ (A ∪ B) := by
    rw [← E.diff] at hi hj
    rw [← F.diff] at hi' hj'
    intro y hy
    by_cases hs : y ∈ S
    · apply mem_union_left
      refine mem_sdiff.mpr ⟨hs,?_⟩
      simp only [mem_insert,mem_singleton]
      rcases mem_union.mp hy with h|h <;> rintro (rfl|rfl)
      · exact (mem_sdiff.mp hi).2 h
      · exact (mem_sdiff.mp hj).2 h
      · exact (mem_sdiff.mp hi').2 h
      · exact (mem_sdiff.mp hj').2 h
    apply mem_union_right
    rw [← E.outside,← F.outside]
    exact (mem_union.mp hy).elim (fun h => mem_union_left _ (mem_sdiff.mpr ⟨h,hs⟩))
      (fun h => mem_union_right _ (mem_sdiff.mpr ⟨h,hs⟩))
  have hs : ({i,j} : Finset _) ⊆ S := insert_subset (E.inside hi)
    (singleton_subset_iff.mpr (E.inside hj))
  have hh := (card_le_card hsub).trans (card_union_le _ _)
  have hc := card_le_card hs
  rw [card_sdiff_of_subset hs] at hh
  rw [card_pair hne] at hh hc
  have := R.size
  omega

end Change
end Row
end
end Cascade
