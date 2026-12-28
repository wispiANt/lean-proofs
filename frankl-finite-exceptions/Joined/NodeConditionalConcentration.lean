module

public import Joined.NodeEmbeddedCounts
public import Joined.NodeEmbeddedSum
public import Joined.NodeMissingDensity
public import Joined.NodeTwoPartVariance

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_conditional_concentration {m N n k l b : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (c : Fin n → ℝ) (K : ℕ) (h₀ u v t : ℝ) (ht : 0 < t)
    (hk : 0 < k) (hl : 0 < l) (hb : 2 ≤ b) (U : RowPair m N)
    (hU : U ∈ productSlice m N (b*k) (b*l))
    (hm : nodeResidual I c K b h₀ (embedParts σ τ U)/(b:ℝ) ∈ Set.Icc (u+t) (v-t)) :
    density (U.1.powersetCard k ×ˢ U.2.powersetCard l)
      (· ∈ nodeAtypical σ τ I c K k l h₀ u v) ≤
      2*(∑ x ∈ embedParts σ τ U, c x ^ 2)/((b:ℝ)*t^2) := by
  let S := U.1.powersetCard k ×ˢ U.2.powersetCard l
  let A := nodeAtypical σ τ I c K k l h₀ u v
  let T (X : RowPair m N) := (∑ x ∈ X.1, c (σ x)) + ∑ y ∈ X.2, c (τ y)
  let R (X : RowPair m N) := nodeResidual I c K 1 h₀ (embedParts σ τ X)
  let μ := nodeResidual I c K b h₀ (embedParts σ τ U)/(b:ℝ)
  have hpos : 0 < (b:ℝ) := by positivity
  have he (X : RowPair m N) (hx : X ∈ productSlice m N k l) :
      T X - T U/(b:ℝ) = R X - μ := by
    unfold R μ nodeResidual
    rw [(node_embedded_counts σ τ I hin hout X hx).2,(node_embedded_counts σ τ I hin hout U hU).2,
      node_embedded_sum σ τ I hin hout c X,node_embedded_sum σ τ I hin hout c U,Nat.cast_mul,Nat.cast_one]
    unfold T
    field_simp
    ring
  have hp (X : RowPair m N) (_ : X ∈ S) :
      (if X ∈ A then (1:ℝ) else 0)*t^2 ≤ (T X-T U/(b:ℝ))^2 := by
    split
    · next h =>
        obtain ⟨hx,hn⟩ := mem_filter.mp h
        rw [one_mul,he X hx]
        change ¬ (u ≤ R X ∧ R X ≤ v) at hn
        change μ ∈ Set.Icc (u+t) (v-t) at hm
        rcases not_and_or.mp hn with h|h
        · nlinarith only [not_le.mp h,hm.1,ht,sq_nonneg (R X-μ+t)]
        · nlinarith only [not_le.mp h,hm.2,ht,sq_nonneg (R X-μ-t)]
    · rw [zero_mul]; exact sq_nonneg _
  have h := expect_le_expect hp
  rw [← expect_mul,expect_indicator_eq] at h
  rw [← div_div, le_div_iff₀ (by positivity), node_embedded_sum σ τ I hin hout (fun i => c i ^ 2) U]
  exact h.trans (node_two_part_variance U (fun x => c (σ x)) (fun y => c (τ y)) hk hl hb hU)

end Window.Pairs
