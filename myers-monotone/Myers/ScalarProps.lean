module

public import Myers.ScalarBase
public import Myers.RectBase

@[expose] public section

namespace Myers.K7
open Finset Rect
variable (o : Bool) (s h : ℕ)

theorem Z_zero (y : ℚ) : Z o s h 0 y = 0 := by
  rw [Z_symm,Z_sum]
  simp

theorem Z_mono {x y z : ℚ} (hx : 0 ≤ x) (hy : y ≤ z) :
    Z o s h x y ≤ Z o s h x z := by
  rw [Z_sum,Z_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (min_le_min_right _ hy) (coeff_nonneg o s hx i)

theorem A_mono {x x' : ℚ} (y : ℚ) (hx : x ≤ x') :
    A o s h x y ≤ A o s h x' y := by
  rw [A_sum,A_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (min_le_min_right _ hx) (sub_nonneg.mpr (coeff_cap o s h y hi))

theorem chord_sum (c : ℕ → ℚ) (hc : ∀ i ∈ range (h+1), 0 ≤ c i) :
    Chord (fun x => ∑ i ∈ range (h+1), c i * min x (R s (h-i))) := by
  intro x y t _ _ ht ht'
  unfold mix
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  let r : ℚ := R s (h-i)
  have he : (1-t)*min x r + t*min y r ≤ min ((1-t)*x + t*y) r := by
    apply le_min
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left (min_le_left _ _) ht)
    · calc
        _ ≤ (1-t)*r + t*r := add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
        _ = r := by ring
  convert mul_le_mul_of_nonneg_left he (hc i hi) using 1
  ring

theorem Z_chord {y : ℚ} (hy : 0 ≤ y) : Chord (fun x => Z o s h x y) := by
  have he : (fun x => Z o s h x y) =
      (fun x : ℚ => ∑ i ∈ range (h+1), coeff o s y i * min x (R s (h-i))) :=
    funext fun x => (Z_symm o s h x y).trans (Z_sum o s h y x)
  rw [he]
  exact chord_sum s h _ fun i _ => coeff_nonneg o s hy i

theorem A_chord (y : ℚ) : Chord (fun x => A o s h x y) := by
  simp_rw [A_sum]
  exact chord_sum s h _ fun i hi => sub_nonneg.mpr (coeff_cap o s h y hi)

def σ (x y : ℚ) := ∑ i ∈ range (h+1), if y < R s (h-i) then coeff o s x i else 0
def slope (x : ℚ) := σ o s h (R s h) x

theorem tangent {x : ℚ} (hx : 0 ≤ x) (y z : ℚ) :
    Z o s h x z ≤ Z o s h x y + σ o s h x y * (z-y) := by
  rw [Z_sum,Z_sum,σ,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hc := coeff_nonneg o s hx i
  split
  next hy =>
    rw [min_eq_left hy.le,← mul_add,show y + (z-y) = z by ring]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hc
  next hy =>
    rw [zero_mul,add_zero,min_eq_right (le_of_not_gt hy)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hc

theorem props : Props (U o s h) (A o s h) (Z o s h) (slope o s h) (σ o s h) where
  A_eq _ _ := rfl
  Z_symm := Z_symm o s h
  U_zero := Z_zero o s h _
  Z_zero y _ := Z_zero o s h y
  U_mono x y _ hxy := by
    rw [U,U,Z_symm o s h x,Z_symm o s h y]
    exact Z_mono o s h (by positivity) hxy
  A_mono _ _ y _ hx _ := A_mono o s h y hx
  A_anti _ _ _ hx _ hy := sub_le_sub_left (Z_mono o s h hx hy) _
  U_chord := Z_chord o s h (by positivity)
  A_chord y _ := A_chord o s h y
  Z_chord _ hy := Z_chord o s h hy
  U_tan x y _ _ := by
    rw [U,U,Z_symm o s h y,Z_symm o s h x]
    exact tangent o s h (by positivity) x y
  l_anti x y _ hxy := by
    unfold slope σ
    apply sum_le_sum
    intro i _
    have := coeff_nonneg o s (show (0:ℚ) ≤ R s h by positivity) i
    split_ifs <;> first | exact le_rfl | assumption | linarith
  A_tan x y z hx _ _ := by
    unfold A
    linarith [tangent o s h hx y z]
  σ_mono x x' y _ hx _ := by
    unfold σ
    apply sum_le_sum
    intro i _
    split
    · exact coeff_mono o s i hx
    · exact le_rfl
end Myers.K7
