module

public import Spanning.NineHit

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

/-- Use tangents at 9 and 19. The only smaller possible closure, of
size 18, incurs two external entries per member of the third block. -/
private theorem ten_arithmetic {l h u c r f j e : Nat} (ll : 2 ≤ l)
    (counts : ClosureBounds 10 4 l h u c r f j e) : False := by
  obtain ⟨size,lower,_,lh,ha,fl,ju,jl,_,localBound,total⟩ := counts
  change 18 ≤ r at lower
  change u*u + 2*(j+f+5*e + 4*u) ≤ 23*u at localBound
  change r*r + 2*(11*h + (4-h)*u + j + f + max ((20-r)*c) (c-(r-19))) + h ≤
      23*r + h*h + 2*(c*h) + 2*e at total
  have lin : (13*r + 2*(11*h + (4-h)*u + j + f + c) + h ≤
      323 + h*h + 2*(h*c) + 2*e ∧ 19 ≤ r) ∨
      (r = 18 ∧ 2*(11*h + (4-h)*u + j + f + 2*c) + h ≤ 90 + h*h + 2*(h*c) + 2*e) := by
    rw [Nat.mul_comm c h] at total
    by_cases eq : r = 18
    · right
      have ge : 2*c ≤ max ((20-r)*c) (c-(r-19)) := by rw [eq]; exact Nat.le_max_left _ _
      have rr : r*r = 324 := by rw [eq]
      omega
    left
    have cc := Nat.le_max_right ((20-r)*c) (c-(r-19))
    have tr := tangent r 19
    omega
  clear total
  have lt : 18*u + 2*(j+f+5*e + 4*u) ≤ 23*u + 81 := by
    have := tangent u 9
    omega
  clear localBound
  have cases : h=2 ∨ h=3 ∨ h=4 := by omega
  rcases cases with rfl|rfl|rfl <;>
    simp only [Nat.reduceSub,Nat.zero_mul,Nat.one_mul] at lin <;>
    rcases lin with h|h <;> omega

theorem ten_hit {n : Nat} {T D : Digraph n} {X Y L : List (Fin n)}
    (hn : 36 ≤ n) (d : Semicomplete D) (h : Strong D 19) (m : Minimum T D)
    (b : Bad 10 T X Y) (eq : X.length = 4) (big : 20 ≤ Y.length)
    (nl : L.Nodup) (sub : L ⊆ X) (ll : 2 ≤ L.length)
    (low : ∀ x ∈ L, indeg T x = 10) (_one : ∀ x ∈ L, entries T X x = 1) :
    ∃ x ∈ L, ∃ y ∈ Y, D y x ∧ 2 ≤ entries T Y y ∧ indeg T y = 11 := by
  apply block_hit (k := 10) (by decide) (by omega) d h m b (by omega) (by omega) big nl sub ll low
  intro h' u c r f j e counts
  rw [eq] at counts
  exact ten_arithmetic ll counts

end Spanning
