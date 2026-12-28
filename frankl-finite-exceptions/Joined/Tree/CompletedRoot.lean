module

public import Joined.Tree.GroupRepair
public import Joined.Tree.TreeRoot

@[expose] public section

open Finset Window

namespace WindowTree

/-- Complementary root orders preclude two real passing groups when their
cutoffs sum to the exchange threshold. Disjointness of the two full pools
is unnecessary, since the outside prefixes may overlap. -/
theorem completed_root_contradiction {a : Parameters} {D : Family a.n} (hD : Admissible a D)
    {m N K z a₁ a₂ b₁ b₂ r₁ r₂ upper budget₁ budget₂ : ℕ}
    (σ : Fin m ↪ Fin a.n) (τ : Fin N ↪ Fin a.n)
    (hparts : (univ.map σ) ∪ (univ.map τ) = univ)
    (hwidth : m = a.t + a.r * K) (hcut : a₁ + a₂ = a.r * K + z)
    (hz : z ≤ a.t) (ho : N ≤ b₁ + b₂) (hr : r₁ + r₂ = a.r)
    (hbudget : budget₁ + budget₂ < z)
    (h₁ : upperRankRepair D (univ.map σ) r₁ a.d upper budget₁
      (orderPrefix σ a₁ ∪ orderPrefix τ b₁))
    (h₂ : upperRankRepair D (univ.map σ) r₂ a.d upper budget₂
      (orderSuffix σ a₂ ∪ orderSuffix τ b₂)) : False := by
  obtain ⟨r, t, n, d⟩ := a
  change r₁ + r₂ = r at hr
  subst r
  obtain ⟨X, Y, hX, _, _, hY, hcost₁⟩ := h₁
  obtain ⟨Z, W, hZ, _, _, hW, hcost₂⟩ := h₂
  let pre : Fin (r₁ + r₂) → Row n := Fin.addCases X Z
  let post : Fin (r₁ + r₂) → Row n := Fin.addCases Y W
  refine root_repair_contradiction hD σ τ hparts hwidth hcut hz ho pre post ?_ ?_ ?_
  · intro i
    exact Fin.addCases (fun j => by simpa [post] using hY j)
      (fun j => by simpa [post] using hW j) i
  · intro x hx
    have hc : x ∈ univ.biUnion X ∨ x ∈ univ.biUnion Z := by
      rw [hX, hZ]
      grind
    rcases hc with h | h
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨Fin.castAdd r₂ i, mem_univ _, by simpa [pre] using hi⟩
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨Fin.natAdd r₁ i, mem_univ _, by simpa [pre] using hi⟩
  · rw [Fin.sum_univ_add]
    exact (by simpa [pre, post] using add_le_add hcost₁ hcost₂ :
      (∑ i : Fin r₁, (pre (Fin.castAdd r₂ i) \ post (Fin.castAdd r₂ i)).card) +
        (∑ i : Fin r₂, (pre (Fin.natAdd r₁ i) \ post (Fin.natAdd r₁ i)).card) ≤
          budget₁ + budget₂).trans_lt hbudget

/-- The sum of the two integer exchange budgets is strictly below the
threshold used at the root. -/
theorem root_budget {J q r₁ r₂ : ℕ} (hq : 0 < q) :
    J*r₁/q + J*r₂/q < J*(r₁+r₂)/q + 1 := by
  have h₁ := Nat.div_mul_le_self (J*r₁) q
  have h₂ := Nat.div_mul_le_self (J*r₂) q
  apply Nat.lt_succ_of_le
  apply (Nat.le_div_iff_mul_le hq).mpr
  rw [Nat.add_mul, Nat.mul_add]
  exact add_le_add h₁ h₂

end WindowTree
