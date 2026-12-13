module
/-
Adapted from github.com/jtraverso/counting-steiner-triple-systems,
commit 52fda83, RequestProject/UpperBound.lean. Apache-2.0; see LICENSE and NOTICE.
Changes: local imports and extraction of the Steiner existence dependency closure.
-/
public import SarvateZhang.Vendor.Basic
@[expose] public section
open Finset
namespace STS
section blocks

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Two distinct blocks of an STS share at most one point. -/
lemma inter_card_le_one {B : Finset (Finset Y)} (hB : IsSTS B) {A A' : Finset Y} (hA : A ∈ B)
    (hA' : A' ∈ B) (hne : A ≠ A') : (A ∩ A').card ≤ 1 := by
  by_contra h
  push_neg at h
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h
  obtain ⟨C, _, hC⟩ := hB.2 x y hxy
  have h1 := hC A ⟨hA, (mem_inter.1 hx).1, (mem_inter.1 hy).1⟩
  have h2 := hC A' ⟨hA', (mem_inter.1 hx).2, (mem_inter.1 hy).2⟩
  exact hne (h1.trans h2.symm)

/-- An STS on a `v`-set has exactly `v(v-1)/6` blocks: `3 |B| = C(v, 2)`. -/
lemma three_mul_card_blocks {B : Finset (Finset Y)} (hB : IsSTS B) :
    3 * B.card = (Fintype.card Y).choose 2 := by
  have hU : B.biUnion (fun A => A.powersetCard 2) = (univ : Finset Y).powersetCard 2 := by
    ext P
    simp only [mem_biUnion, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨A, -, -, hP⟩; exact hP
    · intro hP
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hP
      obtain ⟨A, ⟨hA, hx, hy⟩, -⟩ := hB.2 x y hxy
      refine ⟨A, hA, ?_, hP⟩
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
  have hcard := congrArg Finset.card hU
  rw [card_powersetCard, card_univ, card_biUnion] at hcard
  · rw [← hcard, sum_const_nat (m := 3)]
    · ring
    · intro A hA; rw [card_powersetCard, hB.1 A hA]; rfl
  · intro A hA A' hA' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hP hP'
    rw [mem_powersetCard] at hP hP'
    have := inter_card_le_one hB hA hA' hne
    have : P ⊆ A ∩ A' := subset_inter hP.1 hP'.1
    have := card_le_card this
    omega

end blocks
end STS
