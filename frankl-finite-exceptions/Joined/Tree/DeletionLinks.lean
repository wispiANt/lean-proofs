module

public import Joined.Tree.InitialDeletion

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowTree

variable {α : Type*} [DecidableEq α] [LT α]

/-- Each rejected surviving row through a specified label lifts to one
distinct rejected original row for each deleted initial label. The
conditioning factor in the surviving single-label link can therefore
be read from the two slice sizes. -/
theorem deleted_prefix_rejection_link_count (A B : Finset α) (hAB : Disjoint A B)
    (i : α) (hi : i ∈ A) (horder : ∀ x ∈ B, x < i) (k : ℕ)
    (reject : Finset α → Prop) [DecidablePred reject]
    (hshift : ∀ X : Finset α, i ∈ X → ∀ x ∈ B, x ∉ X →
      x < i → reject X → reject (insert x (X.erase i))) :
    B.card * ((A.powersetCard k).filter (fun X => i ∈ X ∧ reject X)).card ≤
      (((A ∪ B).powersetCard k).filter reject).card := by
  let S := (A.powersetCard k).filter (fun X => i ∈ X ∧ reject X)
  let Q := ((A ∪ B).powersetCard k).filter reject
  let lift (xX : α × Finset α) := insert xX.1 (xX.2.erase i)
  rw [← card_product]
  refine card_le_card_of_injOn lift ?_ ?_
  · intro xX hx
    obtain ⟨hxB,hXS⟩ := mem_product.mp hx
    obtain ⟨hXk,hiX,hR⟩ := mem_filter.mp hXS
    obtain ⟨hXA,hXk⟩ := mem_powersetCard.mp hXk
    have hxX : xX.1 ∉ xX.2 := fun hxX => disjoint_left.mp hAB (hXA hxX) hxB
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,hshift _ hiX _ hxB hxX (horder _ hxB) hR⟩
    · apply insert_subset (mem_union_right A hxB)
      exact (erase_subset i _).trans (hXA.trans subset_union_left)
    · dsimp only [lift]
      rw [card_insert_of_notMem (fun h => hxX (mem_of_mem_erase h)), card_erase_of_mem hiX]
      have h := card_pos.mpr ⟨i,hiX⟩
      omega
  · intro xX hx yY hy heq
    obtain ⟨hxB,hXS⟩ := mem_product.mp hx
    obtain ⟨hyB,hYS⟩ := mem_product.mp hy
    obtain ⟨hXk,hiX,_⟩ := mem_filter.mp hXS
    obtain ⟨hYk,hiY,_⟩ := mem_filter.mp hYS
    have hXA := (mem_powersetCard.mp hXk).1
    have hYA := (mem_powersetCard.mp hYk).1
    have hxy : xX.1 = yY.1 := by
      have h : xX.1 ∈ lift yY := heq ▸ mem_insert_self _ _
      rcases mem_insert.mp h with h | h
      · exact h
      · exact (disjoint_left.mp hAB (hYA (mem_of_mem_erase h)) hxB).elim
    have hxI : xX.1 ≠ i := fun h => disjoint_left.mp hAB hi (h ▸ hxB)
    apply Prod.ext hxy
    have h := congrArg (fun X : Finset α => insert i (X.erase xX.1)) heq
    have hxX : xX.1 ∉ xX.2.erase i := fun h => disjoint_left.mp hAB (hXA (mem_of_mem_erase h)) hxB
    have hxY : xX.1 ∉ yY.2.erase i := fun h => disjoint_left.mp hAB (hYA (mem_of_mem_erase h)) hxB
    simpa only [lift, ← hxy, erase_insert hxX, erase_insert hxY, insert_erase hiX, insert_erase hiY] using h

end WindowTree

namespace WindowTree

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A rejection through an outside label remains rejected when that
label is exchanged for any unused inside label. Double counting over
the inserted label relates the link to rejection at the next rank. -/
theorem outside_rejection_link_count (A : Finset α) (B : Finset β) (y : β)
    (s t : ℕ)
    (reject : Finset α × Finset β → Prop) [DecidablePred reject]
    (hshift : ∀ X Y, y ∈ Y → ∀ x ∈ A, x ∉ X →
      reject (X,Y) → reject (insert x X,Y.erase y)) :
    ((A.powersetCard s ×ˢ B.powersetCard t).filter
      (fun XY => y ∈ XY.2 ∧ reject XY)).card * (A.card-s) ≤
      ((A.powersetCard (s+1) ×ˢ B.powersetCard (t-1)).filter reject).card * (s+1) := by
  let S := (A.powersetCard s ×ˢ B.powersetCard t).filter (fun XY => y ∈ XY.2 ∧ reject XY)
  let T := (A.powersetCard (s+1) ×ˢ B.powersetCard (t-1)).filter reject
  let L (p : Σ _ : Finset α × Finset β, α) :
      Σ _ : Finset α × Finset β, α :=
    ⟨(insert p.2 p.1.1,p.1.2.erase y),p.2⟩
  have hS : (S.sigma fun XY => A \ XY.1).card = S.card * (A.card-s) := by
    rw [card_sigma]
    have hc (XY : Finset α × Finset β) (hXY : XY ∈ S) : (A \ XY.1).card = A.card-s := by
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp (mem_product.mp (mem_filter.mp hXY).1).1
      rw [card_sdiff_of_subset hsub,hcard]
    rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
    rfl
  have hT : (T.sigma fun XY => XY.1).card = T.card * (s+1) := by
    rw [card_sigma]
    have hc (XY : Finset α × Finset β) (hXY : XY ∈ T) : XY.1.card = s+1 :=
      (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hXY).1).1).2
    rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
    rfl
  rw [← hS, ← hT]
  refine card_le_card_of_injOn L ?_ ?_
  · intro p hp
    obtain ⟨hpS,hpX⟩ := mem_sigma.mp hp
    obtain ⟨hpSlices,hy,hpReject⟩ := mem_filter.mp hpS
    obtain ⟨hX,hY⟩ := mem_product.mp hpSlices
    obtain ⟨hxA,hxX⟩ := mem_sdiff.mp hpX
    have hX' := mem_powersetCard.mp hX
    have hY' := mem_powersetCard.mp hY
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_,⟩,mem_insert_self _ _⟩
    · exact mem_powersetCard.mpr ⟨insert_subset hxA hX'.1, by rw [card_insert_of_notMem hxX,hX'.2]⟩
    · exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans hY'.1, by rw [card_erase_of_mem hy,hY'.2]⟩
    · exact hshift _ _ hy _ hxA hxX hpReject
  · rintro ⟨⟨X,Y⟩,x⟩ hp ⟨⟨X',Y'⟩,x'⟩ hq he
    have hxX := (mem_sdiff.mp (mem_sigma.mp hp).2).2
    have hxX' := (mem_sdiff.mp (mem_sigma.mp hq).2).2
    have hyY := (mem_filter.mp (mem_sigma.mp hp).1).2.1
    have hyY' := (mem_filter.mp (mem_sigma.mp hq).1).2.1
    have hxx' : x = x' := congrArg (fun p : Σ _ : Finset α × Finset β, α => p.2) he
    subst x'
    have hX := congrArg (fun p : Σ _ : Finset α × Finset β, α => p.1.1.erase x) he
    have hY := congrArg (fun p : Σ _ : Finset α × Finset β, α => insert y p.1.2) he
    simp only [L, erase_insert hxX, erase_insert hxX'] at hX
    simp only [L, insert_erase hyY, insert_erase hyY'] at hY
    simp [hX,hY]

end WindowTree
