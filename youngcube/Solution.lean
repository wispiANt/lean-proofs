module
public import YoungCube.Scalar
public import YoungCube.Tensor
public import YoungCube.Lower
public import YoungCube.Edge
import Mathlib.Tactic

@[expose] public section
noncomputable section
open scoped ENNReal
namespace YoungCube

private theorem scalar_guard {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (h : Scalar p q 1) :
    p ≤ 2 := by
  have ht := h 1 1 1 0 zero_le_one zero_le_one zero_le_one le_rfl
  rw [pair_flat, pair_zero hq zero_le_one] at ht
  apply (flat_ge_iff hp).mp
  norm_num [outSq] at ht
  exact ht

theorem scalar_region {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Scalar p q 1 ↔ Region p q := by
  constructor
  · intro h
    have hp2 := scalar_guard hp hq h
    have hq2 := scalar_guard hq hp (swap_scalar h)
    refine ⟨hp2, hq2, ?_⟩
    rcases eq_or_lt_of_le hp with h₁|h₁
    · exact Or.inl h₁.symm
    rcases eq_or_lt_of_le hq with h₂|h₂
    · exact Or.inr (Or.inl h₂.symm)
    exact Or.inr (Or.inr ⟨h₁, h₂, by simpa [peak, h₁.ne', hp2, flat] using peak_le hp h,
      by simpa [peak, h₂.ne', hq2, flat] using peak_le hq (swap_scalar h)⟩)
  · rintro ⟨hp2, hq2, rfl | rfl | ⟨h₁, h₂, ha, hb⟩⟩
    · exact scalar_one hq hq2 le_rfl
    · exact swap_scalar (scalar_one hp hp2 le_rfl)
    · exact scalar_upper hp hq le_rfl (by simpa [peak, h₁.ne', hp2, flat] using ha)
        (by simpa [peak, h₂.ne', hq2, flat] using hb)

theorem mixed_young (d : ℕ) (hd : 0 < d) (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Bound d p q 1 ↔ Region p q := by
  rw [← scalar_region hp hq]
  refine ⟨scalar_of_bound hd hp hq, fun h => bound_of_cube hp hq ?_⟩
  intro f g
  simpa using tensor hp hq le_rfl h d f g

theorem edges (d : ℕ) (hd : 0 < d) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    (Bound d 2 p 1 ↔ p = 1) ∧ (Bound d p 2 1 ↔ p = 1) := by
  have h2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  constructor
  · constructor
    · intro h
      exact edge hp ((mixed_young d hd 2 p h2 hp).mp h).2.1 (scalar_of_bound hd h2 hp h)
    · rintro rfl
      exact (mixed_young d hd 2 1 h2 le_rfl).2 ⟨le_rfl,h2,Or.inr (Or.inl rfl)⟩
  · constructor
    · intro h
      exact edge hp ((mixed_young d hd p 2 hp h2).mp h).1 (swap_scalar (scalar_of_bound hd hp h2 h))
    · rintro rfl
      exact (mixed_young d hd 1 2 le_rfl h2).2 ⟨h2,le_rfl,Or.inl rfl⟩

theorem sharp (d : ℕ) (hd : 0 < d) (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsLeast {C | Bound d p q C} (ENNReal.ofReal (Real.sqrt (factor p q)) ^ d) := by
  have hk : 1 ≤ factor p q := le_max_left _ _
  refine ⟨bound_of_cube hp hq (tensor hp hq hk ?_ d), fun _ h => lower hd hp hq hk (factor_min hp hq) h⟩
  apply scalar_upper hp hq hk
  · exact (div_le_iff₀ (flat_pos _)).mp ((le_max_left _ _).trans (le_max_right _ _))
  · exact (div_le_iff₀ (flat_pos _)).mp ((le_max_right _ _).trans (le_max_right _ _))

end YoungCube
