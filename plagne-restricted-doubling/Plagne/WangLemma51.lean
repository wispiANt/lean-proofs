module

public import Plagne.WangBridge

@[expose] public section


/-! # Wang's Lemma 5.1 in groups of odd order

`X +λ Y = {x + y : x ∈ X, y ∈ Y, x ≠ λ y}` for a map `λ : G → G`. If Wang's inequality (1.2)
holds in `G`, `|G|` is odd and `λ` is `y ↦ y`, `y ↦ -2y` or `y ↦ -y/2`, then
`X +λ Y ≠ X + Y` implies `|X| + |Y| ≤ |X +λ Y| + 3`. (Wang, arXiv:2612.06900v1, Lemma 5.1.)
-/

open Finset
open scoped Pointwise

namespace Plagne

variable {G : Type*} [AddCommGroup G]

section
variable [Fintype G] [DecidableEq G]

/-- `X +λ Y`. -/
def lsum (l : G → G) (X Y : Finset G) : Finset G :=
  ((X ×ˢ Y).filter fun p => p.1 ≠ l p.2).image fun p => p.1 + p.2

lemma mem_lsum {l : G → G} {X Y : Finset G} {z : G} :
    z ∈ lsum l X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x ≠ l y ∧ x + y = z := by
  simp [lsum, and_assoc]

lemma lsum_subset (l : G → G) (X Y : Finset G) : lsum l X Y ⊆ X + Y := by
  intro z hz
  obtain ⟨x, hx, y, hy, -, rfl⟩ := mem_lsum.mp hz
  exact add_mem_add hx hy

/-- The triple form behind Lemma 5.1. -/
lemma triple (ho : Odd (Nat.card G)) (hW : WangIneq G) (F₁ F₂ F₃ : Finset G)
    (hdis : ∀ a ∈ F₁, ∀ b ∈ F₂, ∀ c ∈ F₃, a + b + c = 0 → a = b)
    (hex : ∃ a ∈ F₁, ∃ b ∈ F₂, ∃ c ∈ F₃, a + b + c = 0) :
    F₁.card + F₂.card + F₃.card ≤ Fintype.card G + 3 := by
  obtain ⟨a, ha, b, hb, c, hc, e⟩ := hex
  set w := a + b
  have hw : w ∈ F₁ + F₂ := add_mem_add ha hb
  have h := hW F₁ F₂ w hw
  set S := ((F₁ ×ˢ F₂).filter fun p => p.1 ≠ p.2).image fun p => p.1 + p.2
  have rep : (F₁.filter fun x => w - x ∈ F₂).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    simp only [mem_filter] at hx hy
    have ex : x = w - x := hdis x hx.1 _ hx.2 c hc (by rw [← e]; abel)
    have ey : y = w - y := hdis y hy.1 _ hy.2 c hc (by rw [← e]; abel)
    have : x - y = 0 := two_torsion_trivial ho (by
      calc x - y + (x - y) = (x + x) - (y + y) := by abel
        _ = (x + (w - x)) - (y + (w - y)) := by rw [← ex, ← ey]
        _ = 0 := by abel)
    exact sub_eq_zero.mp this
  have disj : Disjoint S (F₃.image Neg.neg) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨⟨hx, hy⟩, ne⟩ := by simpa using hp
    obtain ⟨t, ht, et⟩ := mem_image.mp hz'
    exact ne (hdis x hx y hy t ht (by rw [← et]; abel))
  have c3 : (F₃.image Neg.neg).card = F₃.card := card_image_of_injective _ neg_injective
  have := card_union_of_disjoint disj
  have := card_le_univ (S ∪ F₃.image Neg.neg)
  omega

lemma lemma_5_1 (ho : Odd (Nat.card G)) (hW : WangIneq G) (l : G → G)
    (hl : (∀ x y z : G, x + y + z = 0 → x = l y → x = y) ∨
      (∀ x y z : G, x + y + z = 0 → x = l y → y = z) ∨
      (∀ x y z : G, x + y + z = 0 → x = l y → x = z))
    (X Y : Finset G) (hne : lsum l X Y ≠ X + Y) :
    X.card + Y.card ≤ (lsum l X Y).card + 3 := by
  obtain ⟨s, hs, hsl⟩ := not_subset.mp (fun h => hne (Subset.antisymm (lsum_subset l X Y) h))
  set Z := univ.filter fun z : G => -z ∉ lsum l X Y
  have cZ : Z.card + (lsum l X Y).card = Fintype.card G := by
    have : Z = univ \ (lsum l X Y).image Neg.neg := by
      ext z; simp only [Z, mem_filter, mem_sdiff, mem_univ, true_and, mem_image]
      constructor
      · rintro h ⟨t, ht, rfl⟩; exact h (by simpa using ht)
      · intro h h'; exact h ⟨-z, h', neg_neg z⟩
    rw [this, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ neg_injective,
      card_univ]
    have := card_le_univ ((lsum l X Y).image Neg.neg)
    rw [card_image_of_injective _ neg_injective] at this
    omega
  obtain ⟨x₀, hx₀, y₀, hy₀, rfl⟩ := mem_add.mp hs
  have hz₀ : -(x₀ + y₀) ∈ Z := by simpa [Z] using hsl
  have forced : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x + y + z = 0 → x = l y := by
    intro x hx y hy z hz e
    by_contra ne
    have : -z ∈ lsum l X Y := mem_lsum.mpr ⟨x, hx, y, hy, ne, by rw [← add_neg_cancel_right (x + y) z, e]; abel⟩
    exact (mem_filter.mp hz).2 this
  have e₀ : x₀ + y₀ + -(x₀ + y₀) = 0 := by abel
  rcases hl with h | h | h
  · have := triple ho hW X Y Z (fun a ha b hb c hc e => h a b c e (forced a ha b hb c hc e))
      ⟨x₀, hx₀, y₀, hy₀, _, hz₀, e₀⟩
    omega
  · have := triple ho hW Y Z X
      (fun b hb c hc a ha e => h a b c (by rw [← e]; abel)
        (forced a ha b hb c hc (by rw [← e]; abel)))
      ⟨y₀, hy₀, _, hz₀, x₀, hx₀, by rw [← e₀]; abel⟩
    omega
  · have := triple ho hW X Z Y
      (fun a ha c hc b hb e => h a b c (by rw [← e]; abel)
        (forced a ha b hb c hc (by rw [← e]; abel)))
      ⟨x₀, hx₀, _, hz₀, y₀, hy₀, by rw [← e₀]; abel⟩
    omega

end

/-- The three values of `λ` in odd order satisfy the hypothesis of `lemma_5_1`. -/
lemma lam_one : ∀ x y z : G, x + y + z = 0 → x = id y → x = y := fun _ _ _ _ h => h

lemma lam_neg_two : ∀ x y z : G, x + y + z = 0 → x = -(2 • y) → y = z := by
  intro x y z e h
  rw [h, two_nsmul] at e
  have : z - y = 0 := by
    calc z - y = -(y + y) + y + z := by abel
      _ = 0 := e
  exact (sub_eq_zero.mp this).symm

lemma lam_neg_half (half : G → G) (hh : ∀ y, half y + half y = y) :
    ∀ x y z : G, x + y + z = 0 → x = -half y → x = z := by
  intro x y z e h
  have hy : y = -x + -x := by rw [h, neg_neg, hh]
  rw [hy] at e
  have : z - x = 0 := by
    calc z - x = x + (-x + -x) + z := by abel
      _ = 0 := e
  exact (sub_eq_zero.mp this).symm

end Plagne
