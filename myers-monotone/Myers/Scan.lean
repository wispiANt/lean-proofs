module

public import Myers.Ranks
public import Myers.Moments
public import Myers.Base

@[expose] public section

open Finset
namespace Myers

def bonus (u x y : ℕ) := min (min x y) (u - max x y)

theorem penalty (n u x y z t : ℕ) (hs : x+y+z+t+1 = n)
    (hu : u = n/2) :
    ((y:ℤ)+t)*(x+z) + 2 * bonus u x y ≤
    (u:ℤ)*(n-1-u) + (2 - (n%2 : ℕ) : ℤ) *
      (edgeDist n (x+y) + edgeDist n (x+t) - (n-1-u)) := by
  let r : ℤ := min (y+t : ℕ) (x+z)
  have hr : ((y:ℤ)+t)*(x+z) = r*(n-1-r) := by
    have he : (n:ℤ) = x+y+z+t+1 := by omega
    rw [he]; unfold r; rw [min_def]; split <;> push_cast <;> ring
  rw [hr]
  have h1 : (min x y : ℕ) ≤ x := min_le_left _ _
  have h2 : (min x y : ℕ) ≤ y := min_le_right _ _
  have h3 : x ≤ max x y := le_max_left _ _
  have h4 : y ≤ max x y := le_max_right _ _
  rcases Nat.mod_two_eq_zero_or_one n with he|he
  · have h : (bonus u x y : ℤ) ≤ edgeDist n (x+y) + edgeDist n (x+t) - r := by
      unfold edgeDist r bonus; omega
    have hn : (n:ℤ) = 2*u := by omega
    have hl : r ≤ (u:ℤ)-1 := by unfold r; omega
    rw [he, hn]; push_cast
    nlinarith [show 0 ≤ ((u:ℤ)-1-r)*((u:ℤ)-2-r) by
      rcases le_or_gt r ((u:ℤ)-2) with h'|h'
      · exact mul_nonneg (by omega) (by omega)
      · rw [show (u:ℤ)-1-r = 0 by omega, zero_mul]]
  · have h : 2 * (bonus u x y : ℤ) ≤ edgeDist n (x+y) + edgeDist n (x+t) - r := by
      unfold edgeDist r bonus; omega
    have hn : (n:ℤ) = 2*u+1 := by omega
    have hl : r ≤ (u:ℤ) := by unfold r; omega
    rw [he, hn]; push_cast
    nlinarith [show 0 ≤ ((u:ℤ)-r)*((u:ℤ)-1-r) by
      rcases le_or_gt r ((u:ℤ)-1) with h'|h'
      · exact mul_nonneg (by omega) (by omega)
      · rw [show (u:ℤ)-r = 0 by omega, zero_mul]]

end Myers
