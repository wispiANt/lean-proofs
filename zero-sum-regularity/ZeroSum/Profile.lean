module

public import PaperLib.Combinatorics.Ramsey.HomogeneousRegularity
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

public section
namespace ZeroSum

/-- Simultaneously stabilize all dilates up to T. -/
theorem profile (r T q L : ℕ) (hq : 1 ≤ q) (hL : 1 ≤ L) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ χ : ℕ → Fin r,
      ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ q*d ≤ N ∧ q*a + L*d ≤ N ∧
        ∀ t ≤ T, ∀ u ≤ L, χ (t * (q*a + u*d)) = χ (t * (q*d)) := by
  classical
  let e := Fintype.equivFin (Fin (T+1) → Fin r)
  obtain ⟨N,hN,h⟩ := Nat.exists_homogeneous_brauer_bound
    (Fintype.card (Fin (T+1) → Fin r)) q L hq hL
  refine ⟨N,hN,fun χ => ?_⟩
  obtain ⟨a,d,i,ha,hd,hd',ha',h₀,h₁⟩ := h (fun n => e (fun t => χ (t.val * n.val)))
  refine ⟨a,d,ha,hd,hd',ha',fun t ht u hu => ?_⟩
  exact congrFun (e.injective ((h₁ u hu).trans h₀.symm)) ⟨t, Nat.lt_succ_of_le ht⟩

end ZeroSum
