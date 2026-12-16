module

public import West.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! # Converting the weighted cover bound to an additive bound -/

public section
namespace Papers.arxiv_2606_16921
open _root_.Papers.arxiv_2606_16921.Hypergraph

variable {V : Type*} [Finite V] {H : Hypergraph V} {f : Set V → ℝ}

/-- An exact cover counts each vertex once. A singleton incurs penalty one,
strictly less than the allowance of four thirds in the additive estimate. -/
theorem additive_of_weighted (hr : HasMaxRankLe H 3) (hs : IsSpanning H)
    (hf : IsExactFracEdgeCover H f)
    (hw : 2 * (edgeCoverNum H : ℝ) ≤ (Nat.card V : ℝ) + penalty H f) :
    (edgeCoverNum H : ℝ) ≤ fracWeight H f + (Nat.card V : ℝ) / 6 := by
  have hsum : ∑ e ∈ edgeFinset H, (e.ncard : ℝ) * f e = (Nat.card V : ℝ) := by
    rw [← sum_vertexCoverWeight_eq_sum_ncard_mul]
    calc
      _ = ∑ _ ∈ vertexFinset H, (1 : ℝ) :=
        Finset.sum_congr rfl fun v hv ↦ hf.2 v (mem_vertexFinset.mp hv)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_vertexFinset,
          show H.vertexSet = Set.univ from hs, Set.ncard_univ]
  have hp : 3 * penalty H f + 2 * (Nat.card V : ℝ) ≤ 6 * fracWeight H f := by
    rw [← hsum, penalty, fracWeight_def, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have h := hf.1 e (mem_edgeFinset.mp he)
    have hcard := (hr e (mem_edgeFinset.mp he)).2
    interval_cases e.ncard <;> norm_num [cost] <;> linarith
  linarith
end Papers.arxiv_2606_16921
