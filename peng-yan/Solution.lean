module

public import PengYan
public import Perfect
public import Counterexample
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

open SimpleGraph Papers.arxiv_2602_23801

theorem pengYan : Papers.arxiv_2602_23801.PengYanConjecture := by
  exact pengYanCore

/-- The stronger suggestion fails even on arbitrarily large complete graphs. -/
theorem Obstruction.counterexample (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
      N ≤ Fintype.card V ∧ 3 ≤ Fintype.card V ∧
      (∀ v, Fintype.card V ≤ 2 * (⊤ : SimpleGraph V).degree v) ∧
      ∃ χ : (⊤ : SimpleGraph V).EdgeLabeling V, (⊤ : SimpleGraph V).IsProperEdgeColoring χ ∧
        ∀ u (p : (⊤ : SimpleGraph V).Walk u u), p.IsHamiltonianCycle →
          walkColorCount p χ < (⊤ : SimpleGraph V).minDegree := by
  exact Obstruction.counterexampleCore N

/-- Cheng et al., Section 5, Theorem 1.6 at c = 1/2. Each side has n vertices. -/
theorem matchingEndpoint.{u,v} :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {α : Type v} {χ : G.EdgeLabeling α}, G.IsProperEdgeColoring χ →
      ∀ {n : ℕ}, n₀ ≤ n → IsBalancedBipartite G n →
      (∀ v, (n : ℝ) / 2 ≤ G.degree v) →
      ∃ M : G.Subgraph, M.IsPerfectMatching ∧
        (n : ℝ) / 2 - C * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ subgraphColorCount M χ := by
  refine ⟨4, by norm_num, 1, ?_⟩
  intro V inst G dec α χ proper n hn bal deg
  let D := (n+1)/2
  have hd : ∀ v, D ≤ G.degree v := fun v => by
    have h : (n : ℝ) ≤ 2 * G.degree v := by linarith [deg v]
    have : n ≤ 2 * G.degree v := by exact_mod_cast h
    omega
  obtain ⟨M,hM,hc⟩ := perfectMatchingSqrt hn bal (by omega) hd χ proper
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n : ℝ) ≤ 2 * D := by exact_mod_cast (show n ≤ 2 * D by omega)
  have h₃ : (D : ℝ) ≤ n := by exact_mod_cast (show D ≤ n by omega)
  have err : Real.sqrt (8 * (D+1 : ℝ)) ≤ 4 * Real.sqrt n := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]⟩
  rw [Real.sqrt_eq_rpow (n : ℝ)] at err
  have hpow := Real.rpow_le_rpow_of_exponent_le h₁ (show (1:ℝ)/2 ≤ 2/3 by norm_num)
  exact ⟨M,hM,by linarith⟩
