module

public import Joined.Window.Statements
public import Joined.Recover.LogWidthG3

@[expose] public section

/-! The two orders of quantifiers of Theorem G3: recover fixes the bound of the two
logarithms before the constant, the frame lets the constant depend on the sequence. -/

open Filter

namespace Window

theorem stmt_G3 : Stmt_G3 := by
  intro s hs hlam hZ hW
  obtain ⟨A₁, h₁, hZ⟩ := hZ
  obtain ⟨A₂, h₂, hW⟩ := hW
  obtain ⟨C, hC, h⟩ := Recover.log_width_g3 (max A₁ A₂) (lt_max_of_lt_left h₁)
  have hl : ∀ᶠ i in atTop, 0 ≤ Real.log (s.params i).lam :=
    (Real.tendsto_log_atTop.comp hlam).eventually_ge_atTop 0
  refine ⟨C, hC, fun K hK => ?_⟩
  have := h s hs hlam ?_ ?_ K hK
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using this
  · filter_upwards [hZ, hl] with i h hl
    rw [abs_of_nonneg hl] at h
    exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl))
  · filter_upwards [hW, hl] with i h hl
    rw [abs_of_nonneg hl] at h
    exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hl))

end Window
