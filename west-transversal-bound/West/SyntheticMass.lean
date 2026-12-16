module

public import West.Synthetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! # Mass inequalities for the synthetic substitution -/

@[expose] public section
namespace Papers.arxiv_2606_16921
open _root_.Papers.arxiv_2606_16921.Hypergraph

universe u
variable {V : Type u} [Finite V] {H : Hypergraph V} {x y z a b : V} {f : Set V → ℝ}

namespace Synthetic

open Classical in
lemma pair_sum (H : Hypergraph V) (f : Set V → ℝ) (y z : V) :
    (if {y,z} ∈ H.edgeSet then f {y,z} else 0) =
      ∑ e ∈ edgeFinset H, if e = {y,z} then f e else 0 := by
  simp only [Finset.sum_ite_eq', mem_edgeFinset]

lemma simultaneous (c : SyntheticPreConfig H y z a b) (hr : HasMaxRankLe H 3)
    {e : Set V} (he : e ∈ H.edgeSet) (hy : y ∈ e) (hz : z ∈ e) : e = {y,z} := by
  have hsub : ({y,z} : Set V) ⊆ e := Set.insert_subset hy (Set.singleton_subset_iff.mpr hz)
  have h := (hr e he).2
  by_cases h3 : e.ncard = 3
  · have ha := c.triples e he h3 (.inl hy)
    have hle := Set.ncard_le_ncard (Set.insert_subset hy (Set.insert_subset hz ha))
    rw [Set.ncard_insert_of_notMem (by simp [c.yz, c.ya, c.yb]),
      Set.ncard_insert_of_notMem (by simp [c.za, c.zb]), Set.ncard_pair c.ab] at hle
    omega
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair c.yz]; omega)).symm

lemma low_sum (c : SyntheticPreConfig H y z a b) (hr : HasMaxRankLe H 3)
    (hs : IsSpanning H) (hf : IsExactFracEdgeCover H f) :
    lowWeightAt H f y + lowWeightAt H f z + synT H f y z = 2 := by
  classical
  have h (v : V) := hf.2 v (by rw [show H.vertexSet = Set.univ from hs]; trivial)
  rw [show (2 : ℝ) = vertexCoverWeight H f y + vertexCoverWeight H f z by
    rw [h y, h z]; norm_num]
  simp only [lowWeightAt_def, Finset.sum_filter, synT, vertexCoverWeight_eq_sum_ite,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have hh := (hr e (mem_edgeFinset.mp he)).2
  have hboth := simultaneous c hr (mem_edgeFinset.mp he)
  have hn := Set.ncard_pair c.yz
  by_cases h0 : e.ncard = 0
  · rw [(Set.ncard_eq_zero (Set.toFinite _)).mp h0]; simp
  by_cases h3 : e.ncard = 3
  · have hno : y ∈ e → z ∉ e := fun hy hz => by rw [hboth hy hz] at h3; omega
    by_cases hy : y ∈ e
    · simp [h3, hy, hno hy]
    · simp [h3, hy]
  have heq : e.ncard = 1 ∨ e.ncard = 2 := by omega
  simp [-Set.ncard_eq_one, heq, h3]

open Classical in
lemma balance (c : SyntheticPreConfig H y z a b) (hr : HasMaxRankLe H 3)
    (f : Set V → ℝ) :
    lowWeightAt H f y + lowWeightAt H f z =
      2 * (if {y,z} ∈ H.edgeSet then f {y,z} else 0) +
      synJ H f y z a b + synF H f y z a b + synS H f y z := by
  classical
  rw [pair_sum, synJ, synF, synS, Finset.mul_sum]
  simp only [lowWeightAt_def, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hp : e = {y,z}
  · subst e
    simp [Set.ncard_pair c.yz, c.ya.symm, c.za.symm, c.yb.symm, c.zb.symm, two_mul]
  have hno : y ∈ e → z ∉ e := fun hy hz =>
    hp (simultaneous c hr (mem_edgeFinset.mp he) hy hz)
  simp only [ne_eq, hp, not_false_eq_true, true_and]
  grind


open Classical in
lemma budget (c : SyntheticPreConfig H y z a b)
    (hf : IsExactFracEdgeCover H f) (hxy : x ≠ y) (hxz : x ≠ z)
    (hj : ∀ e ∈ H.edgeSet, e.ncard = 2 → (y ∈ e ∨ z ∈ e) → ¬ (a ∈ e ∨ b ∈ e) → x ∉ e) :
    lowWeightAt H f x + (if {y,z} ∈ H.edgeSet then f {y,z} else 0) +
      synJ H f y z a b + 3 / 2 * synS H f y z ≤ 3 / 2 * penalty H f := by
  classical
  rw [pair_sum, synJ, synS, penalty, Finset.mul_sum, Finset.mul_sum]
  simp only [lowWeightAt_def, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have h := hf.1 e (mem_edgeFinset.mp he)
  by_cases hp : e = {y,z}
  · subst e
    norm_num [hxy, hxz, Set.ncard_pair c.yz, cost]
    linarith
  by_cases h1 : e.ncard = 1
  · have hno : (y ∈ e ∨ z ∈ e) → x ∉ e := by
      obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp h1
      simp only [Set.mem_singleton_iff]
      grind
    norm_num [hp, h1, cost]
    split_ifs <;> first | linarith | grind
  by_cases h2 : e.ncard = 2
  · have hno := hj e (mem_edgeFinset.mp he) h2
    norm_num [hp, h2, cost]
    split_ifs <;> first | linarith | grind
  simp [-Set.ncard_eq_one, hp, h1, h2, cost]

end Synthetic

open Synthetic

open Classical in
theorem synthetic_of_refined (hspan : IsSpanning H) (hf : IsExactFracEdgeCover H f)
    (hr : HasMaxRankLe H 3) (hp : penalty H f < 1) (ho : Odd (Nat.card V))
    (c : SyntheticPreConfig H y z a b)
    (hx : ∀ v, lowWeightAt H f v ≤ lowWeightAt H f x)
    (hxy : x ≠ y) (hxz : x ≠ z)
    (hj : ∀ e ∈ H.edgeSet, e.ncard = 2 → (y ∈ e ∨ z ∈ e) → ¬ (a ∈ e ∨ b ∈ e) → x ∉ e)
    (href : 2 * synT H f y z + (if {y,z} ∈ H.edgeSet then f {y,z} else 0) +
      synJ H f y z a b + 2 * synF H f y z a b + 3 / 2 * synS H f y z < 2)
    (ih : ∀ {W : Type u} [Finite W] (K : Hypergraph W),
      Nat.card W < Nat.card V → Odd (Nat.card W) → IsSpanning K → IsEdgeCovering K →
      HasMaxRankLe K 3 → (∃ g, IsExactFracEdgeCover K g ∧ penalty K g < 1) →
      edgeCoverNum K ≤ (Nat.card W - 1) / 2) :
    edgeCoverNum H ≤ (Nat.card V - 1) / 2 := by
  classical
  have hT : 0 ≤ synT H f y z := by
    refine Finset.sum_nonneg fun e he => ?_
    split <;> first | exact hf.1 e (mem_edgeFinset.mp he) | exact le_rfl
  have hF : 0 ≤ synF H f y z a b := by
    refine Finset.sum_nonneg fun e he => ?_
    split <;> first | exact hf.1 e (mem_edgeFinset.mp he) | exact le_rfl
  have hS : 0 ≤ synS H f y z := by
    refine Finset.sum_nonneg fun e he => ?_
    split <;> first | exact hf.1 e (mem_edgeFinset.mp he) | exact le_rfl
  have hJ : 0 ≤ synJ H f y z a b := by
    refine Finset.sum_nonneg fun e he => ?_
    split <;> first | exact hf.1 e (mem_edgeFinset.mp he) | exact le_rfl
  have htot := low_sum c hr hspan hf
  have hbal := balance c hr f
  have hbud := budget c hf hxy hxz hj
  have hpair : {y,z} ∈ H.edgeSet := by
    by_contra hn
    rw [ite_eq_right hn] at href hbal
    linarith
  rw [ite_eq_left hpair] at href hbal hbud
  refine synthetic_saving hspan hf hr hp ho ⟨c, hpair⟩ ?_ ?_ ih
  · linarith [hx y, hx z]
  · linarith

end Papers.arxiv_2606_16921
