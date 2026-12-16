module

public import Dow.Basic

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! The two-shift count for low-multiplicity labels.
Using both endpoint tests before testing the translates saves two terms in the usual union bound. -/

open Finset
open scoped Pointwise
namespace Dow
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- If at least one label occurs, bound a whole family with bounded
multiplicity and bounded complementary multiplicity, including absent labels. -/
theorem small_labels {X Y F : Finset G} {r u v : ℕ}
    (hr : Degree X Y F r)
    (hu : ∀ i ∈ F, #(fiber X Y i) ≤ u)
    (hv : ∀ i ∈ F, #(holes X Y i) ≤ v)
    (hedge : ∃ i ∈ F, (fiber X Y i).Nonempty) :
    #F ≤ 2*r + u + 2*v := by
  obtain ⟨f, hf, x, hx⟩ := hedge
  obtain ⟨hx, hy⟩ := mem_filter.mp hx
  let y := x - f
  have hrow := hr.row x hx
  have hcol := hr.col y hy
  let A := F.filter fun i => x - i ∈ Y
  let B := F.filter fun i => y + i ∈ X
  let C := F.biUnion fun g => (fiber X Y f).image (fun z => (g, z-x+g))
  let E := F.biUnion fun g => (holes X Y g).image (fun z => (g, z-y))
  let J := F.biUnion fun t => (holes X Y t).image (fun z => (x+t-z, t))
  have cover : F ×ˢ F ⊆ A ×ˢ F ∪ (F ×ˢ B ∪ (C ∪ (E ∪ J))) := by
    rintro ⟨g,t⟩ hgt
    obtain ⟨hg,ht⟩ := mem_product.mp hgt
    simp only [mem_union]
    by_cases h₁ : x - g ∈ Y
    · exact Or.inl (mem_product.mpr ⟨mem_filter.mpr ⟨hg,h₁⟩,ht⟩)
    refine Or.inr ?_
    by_cases h₂ : y + t ∈ X
    · exact Or.inl (mem_product.mpr ⟨hg,mem_filter.mpr ⟨ht,h₂⟩⟩)
    refine Or.inr ?_
    let z := x - g + t
    have he : z - x + g = t := by dsimp [z]; abel
    by_cases h₃ : z ∈ X
    · by_cases h₄ : z - f ∈ Y
      · exact Or.inl (mem_biUnion.mpr ⟨g,hg,mem_image.mpr
          ⟨z,mem_filter.mpr ⟨h₃,h₄⟩,Prod.ext rfl he⟩⟩)
      have he' : y + t - g = z - f := by dsimp [y,z]; abel
      exact Or.inr (Or.inl (mem_biUnion.mpr ⟨g,hg,mem_image.mpr
        ⟨y+t,mem_filter.mpr ⟨mem_compl.mpr h₂,mem_compl.mpr (he'.symm ▸ h₄)⟩,
          Prod.ext rfl (add_sub_cancel_left y t)⟩⟩))
    · have he' : z - t = x - g := add_sub_cancel_right _ _
      have he'' : x + t - z = g := by dsimp [z]; abel
      exact Or.inr (Or.inr (mem_biUnion.mpr ⟨t,ht,mem_image.mpr
        ⟨z,mem_filter.mpr ⟨mem_compl.mpr h₃,mem_compl.mpr (he'.symm ▸ h₁)⟩,
          Prod.ext he'' rfl⟩⟩))
  have hc : #C ≤ #F * u := card_biUnion_le_card_mul _ _ _ fun _ _ =>
    card_image_le.trans (hu f hf)
  have he : #E ≤ #F * v := card_biUnion_le_card_mul _ _ _ fun i hi =>
    card_image_le.trans (hv i hi)
  have hj : #J ≤ #F * v := card_biUnion_le_card_mul _ _ _ fun i hi =>
    card_image_le.trans (hv i hi)
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ⟨f,hf⟩)
  calc
    #F * #F = #(F ×ˢ F) := (card_product _ _).symm
    _ ≤ _ := card_le_card cover
    _ ≤ #F*r + (#F*r + (#F*u + (#F*v + #F*v))) := by
      repeat' first | apply (card_union_le _ _).trans; apply Nat.add_le_add
                    | assumption
                    | rw [card_product, mul_comm #A]; exact Nat.mul_le_mul_left _ hrow
                    | rw [card_product]; exact Nat.mul_le_mul_left _ hcol
    _ = _ := by ring

/-- In prime order there are at most h+1 absent labels before deletions. -/
theorem absent_labels {p : ℕ} [Fact p.Prime] {X Y F : Finset (ZMod p)} {h : ℕ}
    (hx : X.Nonempty) (hy : Y.Nonempty) (hsize : p ≤ #X + #Y + h)
    (ha : ¬ ∃ i ∈ F, (fiber X Y i).Nonempty) : #F ≤ h + 1 := by
  rcases F.eq_empty_or_nonempty with hF|hF
  · simp [hF]
  have hs : F + Y ⊆ Xᶜ := by
    intro z hz
    obtain ⟨f,hf,y,hy',rfl⟩ := mem_add.mp hz
    apply mem_compl.mpr
    intro hz'
    exact ha ⟨f,hf,f+y,mem_filter.mpr ⟨hz',by simpa using hy'⟩⟩
  have hc := (ZMod.cauchy_davenport (Fact.out : p.Prime) hF hy).trans (card_le_card hs)
  rw [card_compl, ZMod.card] at hc
  have := card_pos.mpr hx
  have := card_pos.mpr hy
  have hp := (Fact.out : p.Prime).pos
  omega

/-- Low labels at or above the critical line. -/
theorem represented_small_labels {X Y F : Finset G} {r u : ℕ}
    (hr : Degree X Y F r)
    (hsize : Fintype.card G ≤ #X + #Y)
    (hu : ∀ i ∈ F, #(fiber X Y i) ≤ u)
    (hrep : ∀ i ∈ F, (fiber X Y i).Nonempty) :
    #F ≤ 2*r + 3*u := by
  rcases F.eq_empty_or_nonempty with hF|⟨f,hf⟩
  · simp [hF]
  have hv : ∀ i ∈ F, #(holes X Y i) ≤ u := by
    intro i hi
    exact (holes_card_le (h := 0) (by simpa using hsize) i).trans (hu i hi)
  have := small_labels hr hu hv ⟨f,hf,hrep f hf⟩
  omega

/-- In prime order, low labels include sums absent before deletion. -/
theorem prime_small_labels {p : ℕ} [Fact p.Prime] {X Y F : Finset (ZMod p)} {h r u : ℕ}
    (hr : Degree X Y F r) (hrpos : 0 < r)
    (hx : X.Nonempty) (hy : Y.Nonempty) (hsize : p ≤ #X + #Y + h)
    (hu : ∀ i ∈ F, #(fiber X Y i) ≤ u) :
    #F ≤ 2*r + 3*u + 2*h := by
  by_cases ha : ∃ i ∈ F, (fiber X Y i).Nonempty
  · have hv : ∀ i ∈ F, #(holes X Y i) ≤ u + h := by
      intro i hi
      exact (holes_card_le (h := h) (by simpa [ZMod.card] using hsize) i).trans
        (Nat.add_le_add_right (hu i hi) _)
    have := small_labels hr hu hv ha
    omega
  have := absent_labels hx hy hsize ha
  omega

end Dow
