module

public import Mathlib

@[expose] public section

/-! Analytic interface for rectangle tests. All functions are accessed only on
nonnegative rational points. Slopes are the same one-sided choice at all
points of the same step. -/
namespace Myers.Rect

def mix (t a b : ℚ) : ℚ := (1-t)*a + t*b

def Chord (g : ℚ → ℚ) : Prop :=
  ∀ x y t, 0 ≤ x → x ≤ y → 0 ≤ t → t ≤ 1 → mix t (g x) (g y) ≤ g (mix t x y)

structure Props (U : ℚ → ℚ) (A Z : ℚ → ℚ → ℚ) (l : ℚ → ℚ) (σ : ℚ → ℚ → ℚ) : Prop where
  A_eq : ∀ x y, A x y = U x - Z x y
  Z_symm : ∀ x y, Z x y = Z y x
  U_zero : U 0 = 0
  Z_zero : ∀ y, 0 ≤ y → Z 0 y = 0
  U_mono : ∀ x y, 0 ≤ x → x ≤ y → U x ≤ U y
  A_mono : ∀ x x' y, 0 ≤ x → x ≤ x' → 0 ≤ y → A x y ≤ A x' y
  A_anti : ∀ x y y', 0 ≤ x → 0 ≤ y → y ≤ y' → A x y' ≤ A x y
  U_chord : Chord U
  A_chord : ∀ y, 0 ≤ y → Chord (fun x => A x y)
  Z_chord : ∀ y, 0 ≤ y → Chord (fun x => Z x y)
  U_tan : ∀ x y, 0 ≤ x → 0 ≤ y → U y ≤ U x + l x * (y-x)
  l_anti : ∀ x y, 0 ≤ x → x ≤ y → l y ≤ l x
  A_tan : ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → A x y - σ x y * (z-y) ≤ A x z
  σ_mono : ∀ x x' y, 0 ≤ x → x ≤ x' → 0 ≤ y → σ x y ≤ σ x' y

end Myers.Rect
