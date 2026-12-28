module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

/-- A full centered trial sum has a rectangular index set after
changing from total rank and first split to the two row ranks.
The value of `shift` selects the ordinary split or the adjacent
overlapping split. -/
theorem curvature_trial_rectangle (M : ℕ) (shift : ℤ) (hs : shift = 0 ∨ shift = -1)
    (F : ℤ → ℤ → ℤ → ℝ) :
    let J := Ioc (-(M : ℤ)) (M : ℤ)
    let Z := Ioc (-2*(M : ℤ)) (2*(M : ℤ))
    (∑ z ∈ Z, ∑ i ∈ J, if z-i-shift ∈ J then F z i (z-i-shift) else 0) =
      ∑ i ∈ J, ∑ j ∈ J, F (i+j+shift) i j := by
  classical
  intro J Z
  rw [← sum_product Z J (fun p => if p.1-p.2-shift ∈ J then F p.1 p.2 (p.1-p.2-shift) else 0),
    ← sum_product J J (fun p => F (p.1+p.2+shift) p.1 p.2)]
  let A := (Z ×ˢ J).filter (fun p => p.1-p.2-shift ∈ J)
  have hA : (∑ p ∈ Z ×ˢ J, if p.1-p.2-shift ∈ J then F p.1 p.2 (p.1-p.2-shift) else 0) =
      ∑ p ∈ A, F p.1 p.2 (p.1-p.2-shift) := by
    rw [sum_filter]
  rw [hA]
  refine sum_nbij' (fun p => (p.2,p.1-p.2-shift)) (fun p => (p.1+p.2+shift,p.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact mem_product.mpr ⟨(mem_product.mp h₁).2,h₂⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    have hi : p.1 ∈ Ioc (-(M : ℤ)) (M : ℤ) := h₁
    have hj : p.2 ∈ Ioc (-(M : ℤ)) (M : ℤ) := h₂
    have hZ : p.1+p.2+shift ∈ Z := by
      dsimp only [Z]
      rw [mem_Ioc] at hi hj ⊢
      omega
    have hback : p.1+p.2+shift-p.1-shift = p.2 := by ring
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hZ,h₁⟩,by simp only [hback]; exact h₂⟩
  · intro p _
    exact Prod.ext (by dsimp; ring) rfl
  · intro p _
    exact Prod.ext rfl (by dsimp; ring)
  · intro p _
    have hR : p.2+(p.1-p.2-shift)+shift = p.1 := by ring
    simp only [hR]

/-- The two quadratic trial sums can be subtracted after the
same rectangular reindexing, with the two exact total offsets. -/
theorem curvature_trial_overlap_reindex (M : ℕ) (F G : ℤ → ℤ → ℤ → ℝ) :
    let J := Ioc (-(M : ℤ)) (M : ℤ)
    let Z := Ioc (-2*(M : ℤ)) (2*(M : ℤ))
    (∑ z ∈ Z, ∑ i ∈ J,
      ((if z-i ∈ J then F z i (z-i) else 0)-(if z-i+1 ∈ J then G z i (z-i+1) else 0))) =
      ∑ i ∈ J, ∑ j ∈ J, (F (i+j) i j-G (i+j-1) i j) := by
  intro J Z
  have hf := curvature_trial_rectangle M 0 (Or.inl rfl) F
  have hg := curvature_trial_rectangle M (-1) (Or.inr rfl) G
  dsimp only at hf hg
  simp only [sub_zero,add_zero] at hf
  simp only [sub_neg_eq_add,← sub_eq_add_neg] at hg
  simp only [sum_sub_distrib]
  rw [hf,hg]

end WindowTree
