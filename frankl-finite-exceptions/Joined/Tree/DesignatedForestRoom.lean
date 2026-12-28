module

public import Joined.Tree.DesignatedForestRealization

@[expose] public section

open Finset Window WindowMerge
open scoped BigOperators

namespace WindowTree

/-- The root budgets and every non-root sample fit after removing
the actual holes and repeats. The two parts use separate central
sizes throughout. -/
theorem designated_forest_room {m N r K g t u z holes repeats : ℕ}
    (hI : m = r*K+t) (hO : N+t+u = r*g)
    (hh : holes+z = t) (hR : repeats+z = t+u)
    (hN : 19*(r*g) ≤ 20*N) :
    m-holes = r*K+z ∧ N-repeats+z+2*repeats = r*g ∧ 4*(r*g) ≤ 5*(N-repeats) := by
  omega

theorem designated_forest_receiving_room {r g repeats rows : ℕ}
    (hr : 0 < r) (hg : 20 ≤ g) (hR : 20*repeats ≤ r*g) (hrows : r ≤ 3*rows) :
    4*(repeats/rows+1) ≤ g := by
  have hrow : 0 < rows := by omega
  let s := repeats/rows
  have hsr : s*rows ≤ repeats := Nat.div_mul_le_self _ _
  have h₁ : 20*(s*rows) ≤ (3*rows)*g :=
    (Nat.mul_le_mul_left _ hsr).trans (hR.trans (Nat.mul_le_mul_right g hrows))
  have h₂ : 20*s ≤ 3*g := by
    apply (Nat.le_of_mul_le_mul_right · hrow)
    convert h₁ using 1 <;> ring
  change 4*(s+1) ≤ g
  omega

theorem designated_nonroot_pool_room {m N r K g L t u z holes repeats b : ℕ}
    (hI : m = r*K+t) (hO : N+t+u = r*g)
    (hh : holes+z = t) (hR : repeats+z = t+u)
    (hN : 19*(r*g) ≤ 20*N) (hL : 20*L ≤ g)
    (hb : 5*b ≤ 3*r) :
    b*(K-L) ≤ m-holes ∧ b*(g+L) ≤ N-repeats := by
  obtain ⟨hi,_,ho⟩ := designated_forest_room hI hO hh hR hN
  have hbr : b ≤ r := by omega
  refine ⟨(Nat.mul_le_mul hbr (Nat.sub_le _ _)).trans (by omega),?_⟩
  have h₁ := Nat.mul_le_mul_right (g+L) hb
  have h₂ := Nat.mul_le_mul_left (3*r) hL
  have h₃ : 100*(b*(g+L)) ≤ 63*(r*g) := by
    nlinarith only [h₁,h₂]
  omega

/-- Both top groups give the receiving room and the branch occupancy
normalization required for the actual marked experiment. -/
theorem designated_top_group_room {r g repeats a b : ℕ}
    (hr : 0 < r) (hg : 20 ≤ g) (hR : 20*repeats ≤ r*g)
    (hs : a+b = r) (ha : 5*a ≤ 3*r) (hb : 5*b ≤ 3*r) :
    r ≤ 3*a ∧ r ≤ 3*b ∧ 4*(repeats/a+1) ≤ g ∧ 4*(repeats/b+1) ≤ g := by
  have h₁ : r ≤ 3*a := by omega
  have h₂ : r ≤ 3*b := by omega
  exact ⟨h₁,h₂,designated_forest_receiving_room hr hg hR h₁,designated_forest_receiving_room hr hg hR h₂⟩

/-- The two prescribed repair budgets remain strictly below the
deficit after omitting exactly the designated holes. -/
theorem designated_root_repair_budget {J q r t holes z a b : ℕ}
    (hq : 0 < q) (hz : z = J*r/q+1) (hh : holes+z = t) (hs : a+b = r) :
    holes+J*a/q+J*b/q < t := by
  have h := Nat.add_div_le_add_div (J*a) (J*b) q
  rw [← Nat.mul_add,hs] at h
  omega

end WindowTree
