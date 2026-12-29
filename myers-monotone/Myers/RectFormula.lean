module

public import Myers.Mixed
public import Myers.RectBase

@[expose] public section

namespace Myers.Rect
open Finset

def Step (s h : ℕ) (x : ℚ) (i : ℕ) : Prop :=
  i ≤ h+1 ∧ (∀ p, p < i → (R s p : ℚ) ≤ x) ∧
    (∀ p, i ≤ p → p ≤ h → x < (R s p : ℚ))

def C (s i : ℕ) := ∑ p ∈ range i, R s p
def Q (o : Bool) (s h i : ℕ) : ℕ :=
  if i ≤ h then R (s+o.toNat) (h-i) else 0
def I (o : Bool) (s h i : ℕ) : ℕ :=
  ∑ p ∈ range i, R s p * w (s+o.toNat) (h-p)

structure Formula (o : Bool) (s h : ℕ) (U : ℚ → ℚ) (A Z : ℚ → ℚ → ℚ)
    (l : ℚ → ℚ) (σ : ℚ → ℚ → ℚ) (T : ℚ → ℚ) : Prop extends Props U A Z l σ where
  U_step : ∀ x i, 0 ≤ x → Step s h x i → U x = I o s h i + x * Q o s h i
  l_step : ∀ x i, 0 ≤ x → Step s h x i → l x = Q o s h i
  T_step : ∀ x i, 0 ≤ x → Step s h x i → T x = if i ≤ h then (R s (h-i) : ℚ) else 0
  Z_step : ∀ x y i j, 0 ≤ x → 0 ≤ y → Step s h x i → Step s h y j → i+j ≤ h →
    Z x y = if o then y * C s i + ((h+1-i-j : ℕ) : ℚ)*x*y + x*C s j else x*y
  σ_step : ∀ x y i j, 0 ≤ x → 0 ≤ y → Step s h x i → Step s h y j → i+j ≤ h →
    σ x y = if o then (C s i : ℚ) + ((h+1-i-j : ℕ) : ℚ)*x else x
  A_tail : ∀ x y i j, 0 ≤ x → 0 ≤ y → Step s h x i → Step s h y j → h < i+j →
    A x y = I o s h (h+1) - U y
  σ_tail : ∀ x y i j, 0 ≤ x → 0 ≤ y → Step s h x i → Step s h y j → h < i+j →
    σ x y = Q o s h j
  T_anti : ∀ x y, 0 ≤ x → x ≤ y → T y ≤ T x

end Myers.Rect
