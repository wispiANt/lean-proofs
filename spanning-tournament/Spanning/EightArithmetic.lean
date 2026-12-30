module

public import Init

@[expose] public section
namespace Spanning

private theorem tangent (x i : Nat) : 2*i*x ≤ x*x + i*i := by
  have step (u v : Nat) (le : v ≤ u) : u*v + v*u ≤ u*u + v*v := by
    have h := Nat.mul_le_mul_right (u-v) le
    rw [Nat.mul_sub,Nat.mul_sub] at h
    have := Nat.mul_le_mul_left u le
    omega
  rw [Nat.mul_assoc, Nat.two_mul]
  rcases Nat.le_total i x with h|h
  · have := step x i h
    rw [Nat.mul_comm x i] at this
    omega
  · have := step i x h
    rw [Nat.mul_comm x i] at this
    omega

set_option maxHeartbeats 2000000 in
theorem eight_arithmetic {a l h u c r f j e : Nat}
    (size : h + u + c = r) (lower : 14 ≤ r) (small : c ≤ 7)
    (choices : (a=3 ∧ 3 ≤ l) ∨ (a=4 ∧ 2 ≤ l)) (lh : l ≤ h) (ha : h ≤ a)
    (fu : f ≤ u) (fl : 8+l ≤ f+a) (ju : j ≤ u) (jl : 8+h ≤ j+a)
    (localBound : u*u + 2*(j+f+(7-a)*e + a*u) ≤ 19*u)
    (total : r*r + 2*((8-c)*l + (a-h)*u + j + f +
      max ((16-r)*c) (c-(r-15))) ≤ 19*r + 2*e) : False := by
  have lin : 2*((8-c)*l) + 2*((a-h)*u + j + f) + 2*c + 9*r ≤ 196 + 2*e ∧ 15 ≤ r ∨
      r = 14 ∧ 2*((8-c)*l) + 2*((a-h)*u + j + f) + 4*c ≤ 70 + 2*e := by
    by_cases eq : r = 14
    · right
      have ge : 2*c ≤ max ((16-r)*c) (c-(r-15)) := by rw [eq]; exact Nat.le_max_left _ _
      have rr : r*r = 196 := by rw [eq]
      omega
    left
    have cc := Nat.le_max_right ((16-r)*c) (c-(r-15))
    have tr := tangent r 15
    omega
  clear total
  have t7 := tangent u 7
  have t8 := tangent u 8
  have cases : (a=3 ∧ h=3 ∧ 3 ≤ l) ∨ (a=4 ∧ h=2 ∧ 2 ≤ l) ∨
      (a=4 ∧ h=3 ∧ 2 ≤ l) ∨ (a=4 ∧ h=4 ∧ 2 ≤ l) := by omega
  clear choices
  rcases cases with ⟨rfl,rfl,le⟩|⟨rfl,rfl,le⟩|⟨rfl,rfl,le⟩|⟨rfl,rfl,le⟩ <;>
    have ll := Nat.mul_le_mul_left (8-c) le <;> rw [Nat.mul_comm] at ll <;>
    simp only [Nat.reduceSub,Nat.zero_mul,Nat.one_mul] at localBound lin <;>
    rcases lin with l|l <;> omega

end Spanning
