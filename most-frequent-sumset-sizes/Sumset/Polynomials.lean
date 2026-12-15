module

public import Sumset.Counts
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset
namespace Sumsets.Four

private lemma Rbase {r d : ℕ} (hr : r ≤ d) : R d r = 0 := by
  suffices ray d r = ∅ by simp [R, this]
  ext ⟨t,a⟩
  simp only [ray, mem_filter, mem_product, mem_Icc, notMem_empty, iff_false]
  rintro ⟨⟨_,ha⟩,h⟩
  have := mul_le_mul_of_nonneg_left ha.1 (Int.natCast_nonneg d)
  rw [mul_one] at this
  omega

private lemma Wbase {r e : ℕ} (he : 0 < e) (hr : r ≤ e) : W e r = 0 := by
  suffices plane e r = ∅ by simp [W, this]
  ext ⟨t,a,b⟩
  rw [mem_plane he]
  simp only [notMem_empty, iff_false]
  rintro ⟨ht,ha,hb,h⟩
  have := mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) (Int.natCast_nonneg e)
  rw [mul_one] at this
  omega

lemma Rformula {r d : ℕ} (hd : 0 < d) (hr : r ≤ d) (m : ℕ) :
    2 * R d (d*m+r) = (d : ℤ)*m*(m-1) + 2*r*m := by
  induction m with
  | zero => simp [Rbase hr]
  | succ m ih =>
    rw [show d*m.succ+r = d*m+r+d by rw [Nat.mul_succ]; omega, ray_step hd]
    push_cast
    linear_combination ih

lemma Wone (m : ℕ) :
    6 * W 1 (2*m) = (m : ℤ)*(m-1)*(4*m-5) := by
  induction m with
  | zero => simp [Wbase (by decide : 0 < 1) (by decide : 0 ≤ 1)]
  | succ m ih =>
    rw [show 2*m.succ = 2*m+1+1 by omega, plane_step (by decide), plane_step (by decide)]
    have r₀ := Rformula (by decide : 0 < 2) (by decide : 0 ≤ 2) m
    have r₁ := Rformula (by decide : 0 < 2) (by decide : 1 ≤ 2) m
    simp only [Nat.add_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at r₀ r₁
    push_cast
    linear_combination ih + 3*r₀ + 3*r₁

lemma Wtwo {r : ℕ} (hr : r ≤ 2) (m : ℕ) :
    6 * W 2 (2*m+r) = (m : ℤ)*(m-1)*(2*m-4+3*r) := by
  induction m with
  | zero => simp [Wbase (by decide : 0 < 2) hr]
  | succ m ih =>
    rw [show 2*m.succ+r = 2*m+r+2 by omega, plane_step (by decide)]
    have h := Rformula (by decide : 0 < 2) hr m
    push_cast at h ⊢
    linear_combination ih + 3*h

private lemma combine (q : ℕ) :
    6 * (U q : ℤ) = 3*(6*W 1 q) + 2*(6*W 2 q) - 6*(2*R 3 q) - 6*(2*R 4 q) := by
  rw [decomposition]
  ring

theorem count0 (n : ℕ) : (U (12*n) : ℤ) = (n : ℤ)*(576*(n : ℤ)^2-318*n+47) := by
  apply mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)
  have h := combine (12*n)
  have a := Wone (6*n)
  have b := Wtwo (by decide : 0 ≤ 2) (6*n)
  have c := Rformula (by decide : 0 < 3) (by decide : 0 ≤ 3) (4*n)
  have d := Rformula (by decide : 0 < 4) (by decide : 0 ≤ 4) (3*n)
  rw [show 2*(6*n) = 12*n by omega] at a
  rw [show 2*(6*n)+0 = 12*n by omega] at b
  rw [show 3*(4*n)+0 = 12*n by omega] at c
  rw [show 4*(3*n)+0 = 12*n by omega] at d
  push_cast at a b c d ⊢
  linear_combination h + 3*a + 2*b - 6*c - 6*d

theorem count1 (n : ℕ) : (U (12*n+1) : ℤ) = 3*(n : ℤ)*(192*(n : ℤ)^2-58*n+3) := by
  apply mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)
  have h := combine (12*n+1)
  have a := Wone (6*n)
  have b := Wtwo (by decide : 1 ≤ 2) (6*n)
  have c := Rformula (by decide : 0 < 3) (by decide : 1 ≤ 3) (4*n)
  have d := Rformula (by decide : 0 < 4) (by decide : 1 ≤ 4) (3*n)
  rw [show 2*(6*n) = 12*n by omega] at a
  rw [show 2*(6*n)+1 = 12*n+1 by omega] at b
  rw [show 3*(4*n)+1 = 12*n+1 by omega] at c
  rw [show 4*(3*n)+1 = 12*n+1 by omega] at d
  have e := plane_step (by decide : 0 < 1) (12*n)
  have f := Rformula (by decide : 0 < 2) (by decide : 0 ≤ 2) (6*n)
  rw [show 2*(6*n)+0 = 12*n by omega] at f
  push_cast at a b c d f ⊢
  linear_combination h + 3*a + 2*b - 6*c - 6*d + 18*e + 9*f

theorem count2 (n : ℕ) : (U (12*n+2) : ℤ) = (n : ℤ)*(6*n-1)*(96*n+11) := by
  apply mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)
  have h := combine (12*n+2)
  have a := Wone (6*n+1)
  have b := Wtwo (by decide : 2 ≤ 2) (6*n)
  have c := Rformula (by decide : 0 < 3) (by decide : 2 ≤ 3) (4*n)
  have d := Rformula (by decide : 0 < 4) (by decide : 2 ≤ 4) (3*n)
  rw [show 2*(6*n+1) = 12*n+2 by omega] at a
  rw [show 2*(6*n)+2 = 12*n+2 by omega] at b
  rw [show 3*(4*n)+2 = 12*n+2 by omega] at c
  rw [show 4*(3*n)+2 = 12*n+2 by omega] at d
  push_cast at a b c d ⊢
  linear_combination h + 3*a + 2*b - 6*c - 6*d

end Sumsets.Four
