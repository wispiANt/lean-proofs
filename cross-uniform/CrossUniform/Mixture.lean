module

public import CrossUniform.Orders

@[expose] public section

namespace CrossUniform.Orders

/-- Expectation under a cutoff law specified by the tails q i = P(B ≥ i).
Rank zero represents the empty downset. -/
def blend (q f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | m+1 => blend q f m + q (m+1) * (f (m+1) - f m)

theorem blend_pos_bound (q f : ℕ → ℚ) (m : ℕ) (q0 : q 0 = 1)
    (decr : ∀ i < m, q (i+1) ≤ q i) (hf : ∀ i ≤ m, 0 ≤ f i) :
    q m * f m ≤ blend q f m := by
  induction m with
  | zero => simp [blend,q0]
  | succ m ih =>
    rw [blend]
    have hb := ih (fun i hi => decr i (by omega)) (fun i hi => hf i (by omega))
    have := mul_le_mul_of_nonneg_right (decr m (by omega)) (hf m (by omega))
    linarith

theorem blend_linear (q f g : ℕ → ℚ) (m : ℕ) (a b : ℚ) :
    blend q (fun i => a*f i + b*g i) m = a*blend q f m + b*blend q g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [blend,ih]
    ring

theorem blend_const (q : ℕ → ℚ) (m : ℕ) (c : ℚ) :
    blend q (fun _ => c) m = c := by
  induction m with
  | zero => rfl
  | succ m ih => simp [blend,ih]

theorem blend_step (q : ℕ → ℚ) (m y : ℕ) (l u : ℚ) :
    blend q (fun i => if i ≤ y then l else u) m =
      if m ≤ y then l else l + q (y+1)*(u-l) := by
  induction m with
  | zero => simp [blend]
  | succ m ih =>
    rw [blend,ih]
    rcases lt_trichotomy m y with h | h | h
    · simp [h.le,show m+1 ≤ y by omega]
    · subst m
      simp
    · simp [h.not_ge,show ¬ m+1 ≤ y by omega]

/-- Pointwise mixture of the two sections. When they differ, the only
jump occurs between y and y+1, so only one tail is needed per order. -/
theorem blend_truncation (q W : ℕ → ℚ) {m x y : ℕ}
    (hx : x ≤ m) (h₁ : y ≤ x) (h₂ : x ≤ y+1) :
    blend q (fun b => W (max y (min x b))) m =
      W y + q x * (W x - W y) := by
  rcases h₁.eq_or_lt with h | h
  · subst x
    simp [blend_const]
  · have he : x = y+1 := by omega
    subst x
    have hf : (fun b => W (max y (min (y+1) b))) =
        (fun b => if b ≤ y then W y else W (y+1)) := by
      funext b
      split <;> congr 1 <;> omega
    rw [hf,blend_step,ite_eq_right (by omega : ¬ m ≤ y)]

end CrossUniform.Orders
