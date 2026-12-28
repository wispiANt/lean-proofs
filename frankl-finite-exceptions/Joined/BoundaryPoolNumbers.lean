module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowRanks

def boundaryTargetCount (b j : ℕ) : ℕ := (2*(b+1)+j-1)/j

def boundaryPoolRatio (r b : ℕ) : ℕ := r/(100*(b+1))

/-- The number of targets is the ceiling of twice the interval length
divided by the chosen rank. -/
theorem boundary_target_count_bounds (b j : ℕ) (hj : 0 < j) (hjb : j ≤ b+1) :
    let h := boundaryTargetCount b j
    0 < h ∧ 2*(b+1) ≤ h*j ∧ h*j ≤ 3*(b+1) ∧ h ≤ 3*(b+1) := by
  intro h
  have H := Nat.mod_add_div (2*(b+1)+j-1) j
  have H' := Nat.mod_lt (2*(b+1)+j-1) hj
  change (2*(b+1)+j-1)%j+j*h = _ at H
  rw [mul_comm j h] at H
  have hlo : 2*(b+1) ≤ h*j := by omega
  have hhi : h*j ≤ 3*(b+1) := by omega
  exact ⟨by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at hlo,hlo,hhi,
    (Nat.le_mul_of_pos_right h hj).trans hhi⟩

/-- The chosen pools fit in both parts after deleting one outside
label. No comparison of j with K is needed. -/
theorem boundary_pool_capacity (r b j K g m n : ℕ)
    (hr : 16 ≤ r) (hj : 0 < j) (hjb : j ≤ b+1) (hg : 0 < g)
    (hK : 0 < K) (hm : r*K ≤ m) (hn : r*g ≤ 2*(n+1)) :
    let h := boundaryTargetCount b j
    let R := boundaryPoolRatio r b
    R*(K+j) ≤ m/h ∧ R*(g-j) ≤ n/h := by
  intro h R
  obtain ⟨hh,_,hJ,hH⟩ := boundary_target_count_bounds b j hj hjb
  have hR : R*(100*(b+1)) ≤ r := Nat.div_mul_le_self ..
  have h₂ : h*(K+j) ≤ 6*(b+1)*K := by
    have H := Nat.mul_le_mul_right K hH
    have H' := Nat.le_mul_of_pos_right (3*(b+1)) hK
    rw [Nat.mul_add]
    nlinarith only [H,H',hJ]
  have h₃ : h*(g-j) ≤ 3*(b+1)*g :=
    (Nat.mul_le_mul_left h (Nat.sub_le g j)).trans (Nat.mul_le_mul_right g hH)
  refine ⟨(Nat.le_div_iff_mul_le hh).mpr ?_,(Nat.le_div_iff_mul_le hh).mpr ?_⟩
  · calc
      R*(K+j)*h = R*(h*(K+j)) := by ring
      _ ≤ R*(6*(b+1)*K) := Nat.mul_le_mul_left R h₂
      _ ≤ R*(100*(b+1))*K := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right K (Nat.mul_le_mul_left R (Nat.mul_le_mul_right _ (by decide)))
      _ ≤ r*K := Nat.mul_le_mul_right K hR
      _ ≤ m := hm
  · have hG := Nat.mul_le_mul_right g hR
    have hprod : R*(3*(b+1)*g) ≤ n := by
      have H : 2*(R*(3*(b+1)*g))+2 ≤ R*(100*(b+1))*g ∨ R = 0 := by
        by_cases hz : R = 0
        · exact Or.inr hz
        · left
          have H₁ : 1 ≤ R*(b+1)*g :=
            Nat.succ_le_iff.mpr (Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hz) (by omega)) hg)
          nlinarith only [H₁]
      rcases H with H | H
      · omega
      · simp [H]
    calc
      R*(g-j)*h = R*(h*(g-j)) := by ring
      _ ≤ R*(3*(b+1)*g) := Nat.mul_le_mul_left R h₃
      _ ≤ n := hprod

end WindowRanks
