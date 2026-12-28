module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set

namespace WindowMerge

/-- The random-start split cutoff equals the last time admitting a
successful clipped split. The second child becomes easier when the
start increases at a fixed aggregate time. -/
theorem successful_clipped_split_iff
    (a₀ a₁ b₀ b₁ X : ℝ) (Y : ℝ → ℝ) (z : ℝ)
    (hX : X ∈ Icc a₀ a₁) (hY : ∀ x ∈ Icc a₀ a₁, Y x ∈ Icc b₀ b₁)
    (hz : a₀+b₀ ≤ z)
    (hB : ∀ x x' : ℝ, x ∈ Icc a₀ a₁ → x' ∈ Icc a₀ a₁ → x ≤ x' →
      z-x ∈ Icc b₀ b₁ → z-x' ∈ Icc b₀ b₁ → z-x ≤ Y x → z-x' ≤ Y x') :
    z ≤ X+Y X ↔
      ∃ x ∈ Icc a₀ a₁, x ≤ X ∧ z-x ∈ Icc b₀ b₁ ∧ z-x ≤ Y x := by
  constructor
  · intro h
    by_cases hb : b₀ ≤ z-X
    · have hYx := hY X hX
      refine ⟨X,hX,le_rfl,⟨hb,?_⟩,?_⟩ <;> linarith [hYx.2]
    · let x := z-b₀
      have hx : x < X := by dsimp [x]; linarith only [hb]
      have hxR : x ∈ Icc a₀ a₁ := by
        exact ⟨by dsimp [x]; linarith only [hz],hx.le.trans hX.2⟩
      have ht : z-x = b₀ := by dsimp [x]; linarith
      have hh := hY x hxR
      exact ⟨x,hxR,hx.le,ht.symm ▸ ⟨le_rfl,hh.1.trans hh.2⟩,ht.symm ▸ hh.1⟩
  · rintro ⟨x,hx,hxX,ht,hpass⟩
    by_cases hb : b₀ ≤ z-X
    · have hrel : z-X ∈ Icc b₀ b₁ := ⟨hb,(sub_le_sub_left hxX z).trans ht.2⟩
      linarith only [hB x X hx hX hxX ht hrel hpass]
    · linarith only [hb,(hY X hX).1]

end WindowMerge
