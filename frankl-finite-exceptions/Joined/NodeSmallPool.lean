module

public import Joined.ArtificialStripInterior
public import Joined.NodeDoubleRejection
public import Joined.NodeInteriorVariance
public import Joined.NodeSmallHit

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_small_pool (J : ℕ) (hJ : 0 < J) :
    ∃ (C₁ c₁ : ℝ) (k₀ : ℕ), 0 < C₁ ∧ 0 < c₁ ∧
    ∀ {m N n k l b : ℕ}, k₀ ≤ k → k₀ ≤ l → 5*k ≤ m → 5*l ≤ N →
    b*k ≤ m → b*l ≤ N → ∀
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (c : Fin n → ℝ) (K g L M q : ℕ) (h₀ δ ε P C : ℝ) (D : Family n)
    (hsize : k+l = K+g) (hkl : k ≤ K+L) (hq : 0 < q) (hq' : q ≤ b)
    (hC : 0 ≤ C) (hc : ∀ x, |c x| ≤ C)
    (lo hi u v : ℝ) (hlo : lo+2*C*J ≤ u) (hhi : v+2*C*J ≤ hi) (hu : -ε*P ≤ u)
    (E Z : Finset (RowPair m N))
    (hfail : ∀ U ∈ E, ¬ nodePass I c K g L M q J h₀ δ ε P D b (embedParts σ τ U))
    (htyp : ∀ U ∈ E, U ∉ Z → (b:ℝ)*density (U.1.powersetCard k ×ˢ U.2.powersetCard l)
      (· ∈ nodeAtypical σ τ I c K k l h₀ u v) ≤ 1/4),
    let d := density (productSlice m N k l) (· ∈ nodeStrip σ τ I c K k l h₀ lo hi D)
    let S := productSlice m N (b*k) (b*l)
    d ≤ 1/(4*b) → density S (· ∈ E) ≤ density S (· ∈ Z) +
      4*((b:ℝ)^2*(2*d^(5/4:ℝ))) + 16*(b:ℝ)^2*(C₁*d^(1+c₁)/b + d/(b:ℝ)^(J+1)) := by
  obtain ⟨M₀,hdbl⟩ := node_double_rejection
  obtain ⟨C₁,c₁,K₀,hC₁,hc₁,hvar⟩ := node_interior_variance J hJ
  refine ⟨C₁,c₁,max K₀ M₀,hC₁,hc₁,?_⟩
  intro m N n k l b hk hl hmk hnl hm hn σ τ I hin hout c K g L M q h₀ δ ε P C D
    hsize hkl hq hq' hC hc lo hi u v hlo hhi hu E Z hfail htyp d S hd
  let H := nodeStrip σ τ I c K k l h₀ lo hi D
  let dbl (U : RowPair m N) := 𝔼 X ∈ poolPartitions b k U.1 ×ˢ poolPartitions b l U.2,
    if 2 ≤ (univ.filter fun i => packedRow X i ∈ H).card then (1:ℝ) else 0
  have hb := hq.trans_le hq'
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hv := hvar (by omega : K₀ ≤ k) (by omega : K₀ ≤ l) (by omega : k+k ≤ m)
    (by omega : l+l ≤ N) hb hm hn Hᶜ
  have he : density (productSlice m N k l) (· ∉ Hᶜ) = d := by
    simp [density,d,H]
  dsimp only at hv
  rw [he] at hv
  have ht := hdbl (by omega : M₀ ≤ m) (by omega : M₀ ≤ N) hmk hnl hm hn H
  have h := artificial_small_pool_failure_bound S (fun U => decide (U ∈ E))
    (fun U => decide (U ∈ Z)) dbl (poolInteriorMass k l J Hᶜ) b (interiorMass k l J Hᶜ)
    hb' (hv.1.trans hd) (fun _ _ => expect_nonneg (fun _ _ => by split <;> norm_num))
    (by
      intro U hU hE hZ hD
      simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hE hZ
      exact node_small_hit σ τ I hin hout c K g L M q J h₀ δ ε P C D hsize hkl hq hq' hC hc
        lo hi u v hlo hhi hu U hU (hfail U hE) (htyp U hE hZ) hD)
  simp only [decide_eq_true_eq] at h
  rw [expect_indicator_eq,expect_indicator_eq] at h
  exact h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by norm_num)))
    (mul_le_mul_of_nonneg_left hv.2 (by positivity)))

end Window.Pairs
