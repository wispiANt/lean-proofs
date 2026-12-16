module

public import Dow.Variable

@[expose] public section

/-! Passage between arbitrary deleted pairs and omitted differences. -/
open Finset
open scoped Pointwise
namespace Dow
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

structure Admissible (A B : Finset G) (R : Finset (G × G)) (r : ℕ) : Prop where
  sub : R ⊆ A ×ˢ B
  row : ∀ x ∈ A, #(B.filter fun y => (x,y) ∈ R) ≤ r
  col : ∀ y ∈ B, #(A.filter fun x => (x,y) ∈ R) ≤ r

def restricted (A B : Finset G) (R : Finset (G × G)) : Finset G :=
  ((A ×ˢ B) \ R).image (fun xy => xy.1 + xy.2)

def deleteLabels (A B D : Finset G) : Finset (G × G) :=
  (A ×ˢ B).filter fun xy => xy.1 + xy.2 ∈ D

variable {A B X Y D : Finset G} {R : Finset (G × G)} {r : ℕ}

theorem Admissible.degree (h : Admissible A B R r) (hD : Disjoint D (restricted A B R)) :
    Degree A (-B) D r := by
  have pair (x y : G) (hx : x ∈ A) (hy : y ∈ B) (hs : x+y ∈ D) : (x,y) ∈ R := by
    by_contra hn
    exact disjoint_left.mp hD hs (mem_image.mpr
      ⟨(x,y),mem_sdiff.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hn⟩,rfl⟩)
  constructor
  · intro x hx
    refine le_trans (card_le_card_of_injOn (fun i => i-x) ?_ sub_left_injective.injOn) (h.row x hx)
    intro i hi
    obtain ⟨hi,hy⟩ := mem_filter.mp hi
    have hb : i-x ∈ B := by simpa using hy
    exact mem_filter.mpr ⟨hb,pair _ _ hx hb (by simpa using hi)⟩
  · intro y hy
    have hb : -y ∈ B := by simpa using hy
    refine le_trans (card_le_card_of_injOn (fun i => y+i) ?_ (add_right_injective _).injOn)
      (h.col _ hb)
    intro i hi
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hx,pair _ _ hx hb (by simpa [add_comm y i] using hi)⟩

theorem Degree.realize (hd : Degree X Y D r) :
    Admissible X (-Y) (deleteLabels X (-Y) D) r ∧
      Disjoint D (restricted X (-Y) (deleteLabels X (-Y) D)) := by
  refine ⟨⟨filter_subset ..,?_,?_⟩,?_⟩
  · intro x hx
    refine le_trans (card_le_card_of_injOn (fun y => x+y) ?_ (add_right_injective _).injOn)
      (hd.row _ hx)
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp hxy).2,by simpa using hy⟩
  · intro y hy
    refine le_trans (card_le_card_of_injOn (fun x => x+y) ?_ (add_left_injective _).injOn)
      (hd.col (-y) (by simpa using hy))
    intro x hx
    obtain ⟨hx,hxy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hxy).2,by simpa [add_comm x y] using hx⟩
  · apply disjoint_left.mpr
    intro i hi h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hi⟩)

variable [Fintype G]

theorem Admissible.missing (h : Admissible A B R r) :
    Degree A (-B) (restricted A B R)ᶜ r := h.degree disjoint_compl_left

theorem Degree.attain (hd : Degree X Y D r) :
    ∃ R, Admissible X (-Y) R r ∧ #D ≤ #(restricted X (-Y) R)ᶜ :=
  ⟨_,hd.realize.1,card_le_card (fun _ hi => mem_compl.mpr (disjoint_left.mp hd.realize.2 hi))⟩

/-- Represented sums lost to deletions in an arbitrary finite abelian group. -/
theorem finite_abelian_upper (h : Admissible A B R r) (hg : Fintype.card G ≤ #A + #B) :
    let m := min #A #B
    let d := #((A+B) \ restricted A B R)
    (r = 0 → d = 0) ∧ (m ≤ r → d ≤ 5*r) ∧
      (0 < r → d ≤ 64*r*(Nat.log 2 (2*m/r)+1)+6*r) := by
  let D := (A+B) \ restricted A B R
  have hd : Degree A (-B) D r := h.degree (disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2)
  have he (i) (hi : i ∈ D) : (fiber A (-B) i).Nonempty := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp (mem_sdiff.mp hi).1
    exact ⟨x,mem_fiber.mpr ⟨hx,by simpa using hy⟩⟩
  have hg' : Fintype.card G ≤ #A + #(-B) := by simpa
  refine ⟨?_,fun hr => represented_large_degree hd hg' (by simpa only [card_neg] using hr) he,fun hr => ?_⟩
  · intro hr
    have hsum := hd.sum_le
    have hc : #D ≤ ∑ i ∈ D, #(fiber A (-B) i) := by
      simpa using sum_le_sum (s := D) (fun i hi => show 1 ≤ #(fiber A (-B) i) from card_pos.mpr (he i hi))
    change #D = 0
    rw [hr,mul_zero] at hsum
    omega
  · simpa only [card_neg] using represented_degree_bound hd hg' hr he

end Dow
