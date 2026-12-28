module

public import Mathlib.Tactic
public import Joined.Window.Basic

@[expose] public section

open Finset Window

namespace WindowRanks

def insidePositions {a : Parameters} (b : Split a) (X : Row a.n) : Finset ℕ :=
  (X ∩ initialSegment a.n b.m).image (fun x => b.m - 1 - x.val)

def outsidePositions {a : Parameters} (b : Split a) (X : Row a.n) : Finset ℕ :=
  (X \ initialSegment a.n b.m).image (fun x => x.val - b.m)

private theorem inside_injective {a : Parameters} (b : Split a) :
    Set.InjOn (fun x : Fin a.n => b.m - 1 - x.val) (initialSegment a.n b.m) := by
  intro x hx y hy he
  have h₁ := mem_initialSegment.mp hx
  have h₂ := mem_initialSegment.mp hy
  apply Fin.ext
  change b.m - 1 - x.val = b.m - 1 - y.val at he
  omega

private theorem outside_injective {a : Parameters} (b : Split a) :
    Set.InjOn (fun x : Fin a.n => x.val - b.m) (((initialSegment a.n b.m)ᶜ : Row a.n) : Set (Fin a.n)) := by
  intro x hx y hy he
  have h₁ := mem_compl.mp hx
  have h₂ := mem_compl.mp hy
  rw [mem_initialSegment] at h₁ h₂
  apply Fin.ext
  change x.val - b.m = y.val - b.m at he
  omega

theorem insidePositions_card {a : Parameters} (b : Split a) (X : Row a.n) :
    (insidePositions b X).card = prefixCount b.m X :=
  card_image_of_injOn ((inside_injective b).mono (fun _ h => (mem_inter.mp h).2))

theorem outsidePositions_card {a : Parameters} (b : Split a) (X : Row a.n) :
    (outsidePositions b X).card = X.card - prefixCount b.m X := by
  unfold outsidePositions prefixCount
  rw [card_image_of_injOn ((outside_injective b).mono
    (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2)), card_sdiff, inter_comm]

theorem insidePositions_subset {a : Parameters} (b : Split a) (X : Row a.n) :
    insidePositions b X ⊆ range b.m := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have h := mem_initialSegment.mp (mem_inter.mp hx).2
  apply mem_range.mpr
  omega

theorem outsidePositions_subset {a : Parameters} (b : Split a) (X : Row a.n) :
    outsidePositions b X ⊆ range b.N := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have h := (mem_sdiff.mp hx).2
  rw [mem_initialSegment] at h
  have hlt := x.isLt
  apply mem_range.mpr
  unfold Split.N
  omega

/-- Projection to the two ordered parts determines the original row. -/
theorem rankCoordinates_injective {a : Parameters} (b : Split a) :
    Function.Injective (fun X => (insidePositions b X, outsidePositions b X)) := by
  suffices hsubset : ∀ X Y : Row a.n, insidePositions b X = insidePositions b Y →
      outsidePositions b X = outsidePositions b Y → X ⊆ Y by
    intro X Y h
    simp only [Prod.mk.injEq] at h
    exact le_antisymm (hsubset X Y h.1 h.2) (hsubset Y X h.1.symm h.2.symm)
  intro X Y hI hO x hx
  by_cases hi : x ∈ initialSegment a.n b.m
  · have hm : b.m - 1 - x.val ∈ insidePositions b X := mem_image.mpr ⟨x, mem_inter.mpr ⟨hx, hi⟩, rfl⟩
    rw [hI] at hm
    obtain ⟨y, hy, he⟩ := mem_image.mp hm
    have he' := inside_injective b (mem_inter.mp hy).2 hi he
    exact he' ▸ (mem_inter.mp hy).1
  · have hm : x.val - b.m ∈ outsidePositions b X := mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hx, hi⟩, rfl⟩
    rw [hO] at hm
    obtain ⟨y, hy, he⟩ := mem_image.mp hm
    have he' := outside_injective b (mem_compl.mpr (mem_sdiff.mp hy).2) (mem_compl.mpr hi) he
    exact he' ▸ (mem_sdiff.mp hy).1

/-- The first y reversed inside positions count the labels between m−y
and m in the original ordering. -/
theorem insidePositions_prefixCount {a : Parameters} (b : Split a) (X : Row a.n)
    {y : ℕ} (hy : y ≤ b.m) :
    (insidePositions b X ∩ range y).card = prefixCount b.m X - prefixCount (b.m - y) X := by
  let I := initialSegment a.n b.m
  let J := initialSegment a.n (b.m - y)
  let S := (X ∩ I) \ J
  have hS : S ⊆ I := fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).2
  have he : insidePositions b X ∩ range y = S.image (fun x => b.m - 1 - x.val) := by
    ext k
    simp only [insidePositions, mem_inter, mem_range, mem_image, S, I, J, mem_sdiff, mem_initialSegment]
    constructor
    · rintro ⟨⟨x, ⟨hx, hi⟩, rfl⟩, hlt⟩
      exact ⟨x, ⟨⟨hx, hi⟩, by omega⟩, rfl⟩
    · rintro ⟨x, ⟨⟨hx, hi⟩, hj⟩, rfl⟩
      change ¬ x.val < b.m - y at hj
      exact ⟨⟨x, ⟨hx, hi⟩, rfl⟩, by omega⟩
  have hIJ : J ⊆ I := by
    intro x hx
    exact mem_initialSegment.mpr ((mem_initialSegment.mp hx).trans_le (Nat.sub_le ..))
  have hband : J ∩ (X ∩ I) = X ∩ J := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, hIJ h.2⟩⟩
  rw [he, card_image_of_injOn ((inside_injective b).mono hS)]
  unfold S prefixCount
  change ((X ∩ I) \ J).card = (X ∩ I).card - (X ∩ J).card
  rw [card_sdiff, hband]

/-- The outside positions read forwards from the cut. -/
theorem outsidePositions_prefixCount {a : Parameters} (b : Split a) (X : Row a.n) (y : ℕ) :
    (outsidePositions b X ∩ range y).card = prefixCount (b.m + y) X - prefixCount b.m X := by
  let I := initialSegment a.n b.m
  let J := initialSegment a.n (b.m + y)
  let S := (X ∩ J) \ I
  have hS : S ⊆ Iᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have he : outsidePositions b X ∩ range y = S.image (fun x => x.val - b.m) := by
    ext k
    simp only [outsidePositions, mem_inter, mem_range, mem_image, S, I, J, mem_sdiff, mem_initialSegment]
    constructor
    · rintro ⟨⟨x, ⟨hx, hi⟩, rfl⟩, hlt⟩
      exact ⟨x, ⟨⟨hx, by omega⟩, hi⟩, rfl⟩
    · rintro ⟨x, ⟨⟨hx, hj⟩, hi⟩, rfl⟩
      change x.val < b.m + y at hj
      exact ⟨⟨x, ⟨hx, hi⟩, rfl⟩, by omega⟩
  have hIJ : I ⊆ J := by
    intro x hx
    exact mem_initialSegment.mpr ((mem_initialSegment.mp hx).trans_le (Nat.le_add_right ..))
  have hband : I ∩ (X ∩ J) = X ∩ I := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, hIJ h.2⟩⟩
  rw [he, card_image_of_injOn ((outside_injective b).mono hS)]
  unfold S prefixCount
  change ((X ∩ J) \ I).card = (X ∩ J).card - (X ∩ I).card
  rw [card_sdiff, hband]

end WindowRanks
