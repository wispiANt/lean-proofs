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

/-- Replace the quadratic terms by tangent bounds at 8 and 17.
When the closure has size 16 each member of C pays two external arcs. -/
theorem nine_arithmetic {a l h u c r f j e : Nat}
    (size : h + u + c = r) (lower : 16 ≤ r) (small : c ≤ 8)
    (choices : (a=3 ∧ 3 ≤ l) ∨ (a=4 ∧ 2 ≤ l)) (lh : l ≤ h) (ha : h ≤ a)
    (fl : 9+l ≤ f+a) (ju : j ≤ u) (jl : 9+h ≤ j+a)
    (zero : a + c ≤ 8 → e = 0)
    (localBound : u*u + 2*(j+f+(8-a)*e + a*u) ≤ 21*u)
    (total : r*r + 2*(10*h + (a-h)*u + j + f + max ((18-r)*c) (c-(r-17))) + h ≤
      21*r + h*h + 2*(c*h) + 2*e) : False := by
  have lin : (11*r + 2*(10*h + (a-h)*u + j + f + c) + h ≤
      255 + h*h + 2*(h*c) + 2*e ∧ 17 ≤ r) ∨
      (r = 16 ∧ 2*(10*h + (a-h)*u + j + f + 2*c) + h ≤ 80 + h*h + 2*(h*c) + 2*e) := by
    rw [Nat.mul_comm c h] at total
    by_cases eq : r = 16
    · right
      have ge : 2*c ≤ max ((18-r)*c) (c-(r-17)) := by rw [eq]; exact Nat.le_max_left _ _
      have rr : r*r = 256 := by rw [eq]
      omega
    left
    have cc := Nat.le_max_right ((18-r)*c) (c-(r-17))
    have tr := tangent r 17
    omega
  clear total
  have lt : 16*u + 2*(j+f+(8-a)*e + a*u) ≤ 21*u + 64 := by
    have := tangent u 8
    omega
  clear localBound
  have cases : (a=3 ∧ h=3 ∧ 9 ≤ f) ∨ (a=4 ∧ h=2 ∧ 7 ≤ f) ∨
      (a=4 ∧ h=3 ∧ 7 ≤ f) ∨ (a=4 ∧ h=4 ∧ 7 ≤ f) := by omega
  clear choices lh ha fl
  rcases cases with ⟨rfl,rfl,le⟩|⟨rfl,rfl,le⟩|⟨rfl,rfl,le⟩|⟨rfl,rfl,le⟩ <;>
    simp only [Nat.reduceSub,Nat.zero_mul,Nat.one_mul] at lt lin <;>
    rcases lin with l|l <;> omega

end Spanning
