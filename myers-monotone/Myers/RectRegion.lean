module

public import Myers.RectFormula

@[expose] public section

namespace Myers.Rect

def Small (o : Bool) (s h i₀ : ℕ) : Prop :=
  2*i₀ ≤ h ∧ ∀ i, 1 ≤ i → i ≤ i₀ →
    2 * R s i ≤ R s (h-i+1) ∧
    2 * R s i * (if o then (h+1-2*i) * R s i + 2*C s i else R s i) ≤ I o s h i

def Tail (o : Bool) (s h j : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ h ∧ R (s+o.toNat) 1 ≤ w s h ∧
  ∀ i, j ≤ i → i < h →
    5 * R s (h-i) * Q o s h i + 2 * (I o s h i + R s i * Q o s h i) ≤ 2 * I o s h (h+1)

def Win (U : ℚ → ℚ) (A : ℚ → ℚ → ℚ) (u b : ℚ) : Prop :=
  ∃ t, 0 ≤ t ∧ t ≤ b ∧ 0 ≤ U t + A (u+b-t) b + A (b-t) (u+b) - U (u+b+b)

def Covered (o : Bool) (s h : ℕ) (U : ℚ → ℚ) (A : ℚ → ℚ → ℚ) (T : ℚ → ℚ) : Prop :=
  ∃ i₀ j : ℕ, Small o s h i₀ ∧ Tail o s h j ∧ ∀ u b : ℕ,
    R s i₀ ≤ u+b → u < R s (j-1) → 1 ≤ b → (b : ℚ) < R s (j-1) + T (R s (j-1)) →
    (u : ℚ) < T b → (b : ℚ) < T u → Win U A u b

end Myers.Rect
