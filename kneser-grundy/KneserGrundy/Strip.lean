module

public import KneserGrundy.Growth
public import KneserGrundy.BoundsTiny
public import KneserGrundy.BoundsBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section
namespace KneserGrundy.Finite
open Growth

theorem room {r : ℕ} (hr : 64 ≤ r) :
    3 * (r+r).choose r ≤ 2 * (2*r+1).choose (r-1) := by
  have h := Nat.choose_succ_right_eq (2*r) (r-1)
  rw [show r-1+1 = r by omega, show 2*r-(r-1) = r+1 by omega] at h
  have h' := Nat.choose_mul_succ_eq (2*r) (r-1)
  rw [show 2*r+1-(r-1) = r+2 by omega] at h'
  have hdiff : 3*((r+1)*(r+2)) ≤ 2*(r*(2*r+1)) := by nlinarith
  rw [← two_mul]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (r+1)*(r+2) by positivity)
  calc
    _ = (2*r).choose r * (3*((r+1)*(r+2))) := by ring
    _ ≤ (2*r).choose r * (2*(r*(2*r+1))) := Nat.mul_le_mul_left _ hdiff
    _ = _ := by
      rw [mul_left_comm,← mul_assoc ((2*r).choose r),h,
          mul_right_comm ((2*r).choose (r-1)),h']
      ring

theorem negligible {r : ℕ} (hr : 64 ≤ r) :
    2 * (2*r+1).choose 2 ≤ (r+r).choose r := by
  have hmid := Nat.choose_le_middle 3 (2*r)
  rw [Nat.mul_div_cancel_left r (by decide : 0 < 2)] at hmid
  rw [← two_mul]
  apply le_trans _ hmid
  have h := Nat.choose_succ_right_eq (2*r) 2
  have h' := Nat.choose_mul_succ_eq (2*r) 2
  have hl : 6 * (2*r+1) ≤ (2*r-2)*(2*r+1-2) := by
    have he : 12 ≤ 2*r-2 := by omega
    have hh := Nat.mul_le_mul_right (2*r+1-2) he
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3 * (2*r+1-2) by exact Nat.mul_pos (by decide) (by omega))
  calc
    _ = 6 * ((2*r+1).choose 2 * (2*r+1-2)) := by ring
    _ = (2*r).choose 2 * (6*(2*r+1)) := by rw [← h']; ring
    _ ≤ (2*r).choose 2 * ((2*r-2)*(2*r+1-2)) := Nat.mul_le_mul_left _ hl
    _ = _ := by rw [← mul_assoc,← h,mul_assoc]

theorem large_segment {n r k : ℕ} (hr : 64 ≤ r) (hn : 3*r ≤ n)
    (hl : (n-r+1).choose 2 < k) (hk : k ≤ (r+r).choose r) :
    2*k ≤ B n r k k := by
  have h0 : (r+r).choose r ≤ (n-1-r+(r-12)).choose (r-12) := by
    have h := end_size (r-64)
    rw [show 2*(r-64)+128 = r+r by omega,show r-64+64 = r by omega,
      show r-64+52 = r-12 by omega] at h
    exact h.trans (Nat.choose_le_choose _ (by omega))
  have hex : ∃ j : ℕ, 2 ≤ j ∧ k ≤ (n-1-r+j).choose j := ⟨r-12,by omega,hk.trans h0⟩
  let j := Nat.find hex
  have hmin : 2 ≤ j ∧ k ≤ (n-1-r+j).choose j := Nat.find_spec hex
  have hm : j ≤ r-12 := Nat.find_min' hex ⟨by omega,hk.trans h0⟩
  have hj : 3 ≤ j := by
    by_contra! h
    have he : j = 2 := by omega
    rw [he,show n-1-r+2 = n-r+1 by omega] at hmin
    omega
  have hprev : (n-1-r+(j-1)).choose (j-1) ≤ k := by
    by_contra! h
    exact Nat.find_min hex (show j-1 < j by omega) ⟨by omega,h.le⟩
  exact (Nat.mul_le_mul_left 2 hmin.2).trans
    ((block_ratio hr hn hj hm).trans (block hn (by omega) (by omega) hprev))

theorem strip {n r : ℕ} (hr : 64 ≤ r) (hn : 3*r ≤ n) (hm : n ≤ 4*r+1) :
    Balanced n r := by
  let u := min r (n-2*r-2)
  have hu : 3 ≤ u := by unfold u; omega
  have hur : u ≤ r := min_le_left _ _
  have h₁ : (n-u-1).choose (n-r-1) ≤ (2*r+1).choose 2 := by
    by_cases he : u = r
    · rw [he,Nat.choose_self]
      exact Nat.choose_pos (by omega)
    have hu' : r-u = 1 ∨ r-u = 2 := by unfold u at *; omega
    have hx : n-u-1 = 2*r+1 := by unfold u at *; omega
    rw [Nat.choose_symm_of_eq_add (a := n-r-1) (b := r-u) (by omega),hx]
    rcases hu' with h|h
    · rw [h]
      exact Nat.choose_le_succ_of_lt_half_left (by omega)
    · rw [h]
  have h₂ := Nat.choose_le_choose (r-1) (show 2*r+1 ≤ n-u-1 by unfold u; omega)
  have h₃ := room hr
  have h₄ := negligible hr
  refine ⟨u,hu,hur,by omega,?_⟩
  intro k hl hk
  by_cases h : k ≤ (n-r+1).choose 2
  · exact small hr hn hm hl h
  exact large_segment hr hn (by omega) (by omega)

end KneserGrundy.Finite
