module

public import Spanning.FiveSideArithmetic

@[expose] public section
namespace Spanning

/-- Bound the two quadratics by tangents at k−1 and 2k−a−1. Keep
the stronger external charge when the closure has order 2k−2. -/
theorem fourteen_four_score {k a l h u c r f j e q : Nat}
    (hk : 13 ≤ k) (hi : k ≤ 17) (ha4 : a = 4) (ll : 2 ≤ l)
    (counts : ScoreBounds 1 k a l h u c r f j e)
    (charge : r*r + 2*((k+1)*h + (a-h)*u + j + (f+q) + max ((2*k-r)*c) (c-(r-(2*k-1)))) + h ≤
        (2*k+3)*r + h*h + 2*(c*h) + 2*e) :
    r ≤ 2*k-1 ∧ q+u+2 < (k-2)/2+k := by
  obtain ⟨size,lower,small,lh,ha,fl,ju,jl,zero,localBound,total⟩ := counts
  have sum := cancel_source size ha charge
  clear total charge
  have loc1 : 2*(k-1)*u + 2*(j+f+(k-1-a)*e+a*u) ≤ (2*k+3)*u+(k-1)*(k-1) := by
    have := tangent u (k-1)
    omega
  clear localBound
  let t := 2*k-a-1
  have lin :
      (r = 2*k-2 ∧ 2*t*(u+c) + 2*(a*u+j+(f+q)+2*c) ≤ (2*k+3)*(u+c)+2*e+t*t) ∨
      (2*k-1 ≤ r ∧ 2*t*(u+c) + 2*(a*u+j+(f+q)+c+2*k) ≤ (2*k+3)*(u+c)+2*e+t*t+2*(r+1)) := by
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
  subst a
  have range : k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 := by omega
  rcases range with rfl|rfl|rfl|rfl|rfl <;> rcases lin with le|le <;>
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] at le loc1 zero <;> try omega
  all_goals
    have hcases : h=2 ∨ h=3 ∨ h=4 := by omega
    rcases hcases with rfl|rfl|rfl <;> omega

end Spanning
