module

public import Spanning.NineHit

@[expose] public section
namespace Spanning

theorem tangent (x i : Nat) : 2*i*x ≤ x*x + i*i := by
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

/-- Cancel the internal pairs of A to express the total count as a
quadratic in u+c. This avoids a separate case for each possible h. -/
theorem cancel_source {k a h u c r f j e M : Nat}
    (size : h+u+c = r) (ha : h ≤ a)
    (total : r*r + 2*((k+1)*h + (a-h)*u + j + f + M) + h ≤
      (2*k+3)*r + h*h + 2*(c*h) + 2*e) :
    (u+c)*(u+c) + 2*(a*u + j + f + M) ≤ (2*k+3)*(u+c) + 2*e := by
  have square : r*r = h*h + 2*(h*u) + 2*(c*h) + (u+c)*(u+c) := by
    rw [← size,Nat.add_assoc, Nat.add_mul h (u+c),Nat.mul_add h h (u+c),
        Nat.mul_add (u+c) h (u+c),Nat.mul_comm (u+c) h,Nat.mul_add h u c,Nat.mul_comm h c]
    omega
  have prod : (2*k+3)*r = 2*(k*h) + 3*h + (2*k+3)*(u+c) := by
    rw [← size,Nat.add_assoc,Nat.mul_add (2*k+3),Nat.add_mul  _ _ h,Nat.mul_assoc]
  have split : (a-h)*u + h*u = a*u := by rw [← Nat.add_mul,Nat.sub_add_cancel ha]
  rw [square,prod,Nat.add_mul k 1,Nat.one_mul] at total
  omega

/-- Bound the two quadratics by tangents at k and 2k−a−1. Keep
the stronger external charge when the closure has order 2k−2. -/
theorem small_side_arithmetic {w k a l h u c r f j e : Nat}
    (cases : (w=1 ∧ a=4 ∧ 11 ≤ k ∧ k ≤ 12 ∧ 2 ≤ l) ∨
      (w=2 ∧ a=5 ∧ 11 ≤ k ∧ k ≤ 13 ∧ 1 ≤ l))
    (counts : ScoreBounds w k a l h u c r f j e) : False := by
  obtain ⟨size,lower,small,lh,ha,fl,ju,jl,zero,localBound,total⟩ := counts
  have sum := cancel_source size ha total
  clear total
  have loc : 2*k*u + 2*(j+f+(k-w-a)*e+a*u) ≤ (2*k+3)*u+k*k := by
    have := tangent u k
    omega
  clear localBound
  let t := 2*k-a-1
  have lin :
      (r = 2*k-2 ∧ 2*t*(u+c) + 2*(a*u+j+f+2*c) ≤ (2*k+3)*(u+c)+2*e+t*t) ∨
      (2*k-1 ≤ r ∧ 2*t*(u+c) + 2*(a*u+j+f+c+2*k) ≤ (2*k+3)*(u+c)+2*e+t*t+2*(r+1)) := by
    have := tangent (u+c) t
    by_cases eq : r = 2*k-2
    · have ge : 2*c ≤ max ((2*k-r)*c) (c-(r-(2*k-1))) := by
        rw [show 2*k-r = 2 by omega]
        exact Nat.le_max_left _ _
      left
      omega
    right
    have := Nat.le_max_right ((2*k-r)*c) (c-(r-(2*k-1)))
    omega
  clear sum
  unfold t at lin
  rcases cases with ⟨rfl,rfl,hk,hi,ll⟩|⟨rfl,rfl,hk,hi,ll⟩
  · have range : k=11 ∨ k=12 := by omega
    rcases range with rfl|rfl <;> rcases lin with le|le <;>
      simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] at le loc zero <;> omega
  · have range : k=11 ∨ k=12 ∨ k=13 := by omega
    rcases range with rfl|rfl|rfl <;> rcases lin with le|le <;>
      simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] at le loc zero <;> omega

end Spanning
