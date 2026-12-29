module

public import Myers.DenseMiddle
public import Myers.DenseEdge
public import Myers.DenseOrigin
public import Myers.DenseRank

@[expose] public section

/-! Dense range. All coordinates remain unscaled rationals.
The intercept estimate covers small arguments. For the remaining
points, a geometric grid and an estimate for truncated rank sums
replace the logarithmic bounds. -/
namespace Myers.K7
open Central

theorem dense : Dense := by
  intro o s h hs hm hd
  let m := h/2
  have hm' : 24 ≤ m := (dense_bounds s m (by omega) hm hd).2.1
  have H : Central s h m := ⟨hs,hm',by unfold m;omega,by unfold m;omega,hd⟩
  have ht := large_tail o s h (by omega) (by omega)
  intro a b hb hab ha
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' hab
  rw [Nat.cast_add]
  have h₁ : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hu : (0:ℚ) ≤ u := by positivity
  have h₂ : 0 < (b:ℚ) := by linarith
  by_cases hx : R s m ≤ u
  · exact tail_win o s h H.pos ht hb ha (.inl hx)
  have hu' : (u:ℚ) ≤ W s m := Nat.cast_le.mpr (le_of_not_ge hx)
  by_cases hy : 2*W s m ≤ b
  · apply tail_win o s h H.pos ht hb ha
    right;left
    change W s m + T s h (W s m) ≤ b
    linarith [H.T_center]
  by_cases hz : W s m ≤ b
  · exact H.edge o hu hu' hz (le_of_not_ge hy)
  by_cases hl : 2*((u:ℚ)+b) ≤ W s m
  · exact H.origin o (by linarith) h₂.le (by linarith) hl
  by_cases hc : (b:ℚ) ≤ W s m/5
  · exact H.short o h₂.le hc (by linarith) (by linarith)
  exact H.middle o hu hu' h₂ (le_of_not_ge hz) (by linarith) (by linarith)
end Myers.K7
