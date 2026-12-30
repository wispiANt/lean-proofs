module

public import Spanning.FiveSideArithmetic

@[expose] public section
namespace Spanning.SixSide

/-- Bound the two quadratics by tangents at k and 2k−a−1. Keep
the stronger external charge when the closure has order 2k−2. -/
theorem low_arithmetic {k l h u c r f j e : Nat}
    (hk : 13 ≤ k) (hi : k ≤ 17) (ll : 1 ≤ l)
    (counts : ScoreBounds 2 k 6 l h u c r f j e) : False := by
  obtain ⟨size,lower,small,lh,ha,fl,ju,jl,zero,localBound,total⟩ := counts
  have sum := cancel_source size ha total
  clear total
  have loc : 2*k*u + 2*(j+f+(k-2-6)*e+6*u) ≤ (2*k+3)*u+k*k := by
    have := tangent u k
    omega
  clear localBound
  let t := 2*k-6-1
  have lin :
      (r = 2*k-2 ∧ 2*t*(u+c) + 2*(6*u+j+f+2*c) ≤ (2*k+3)*(u+c)+2*e+t*t) ∨
      (2*k-1 ≤ r ∧ 2*t*(u+c) + 2*(6*u+j+f+c+2*k) ≤ (2*k+3)*(u+c)+2*e+t*t+2*(r+1)) := by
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
  have range : k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 := by omega
  rcases range with rfl|rfl|rfl|rfl|rfl <;> rcases lin with le|le <;>
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] at le loc zero <;> omega

end Spanning.SixSide
