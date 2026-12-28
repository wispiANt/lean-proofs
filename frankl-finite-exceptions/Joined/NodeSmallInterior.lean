module

public import Joined.NodeMissingDensity
public import Joined.NodeOrder
public import Joined.NodePackedSlice
public import Joined.NodePartitionRepair
public import Joined.NodeProductExchange

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_small_interior {m N n k l b : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P C : ℝ) (D : Family n)
    (hsize : k+l = K+g) (hkl : k ≤ K+L) (hq : 0 < q) (hq' : q ≤ b)
    (hC : 0 ≤ C) (hc : ∀ x, |c x| ≤ C)
    (lo hi u v : ℝ) (hlo : lo+2*C*J ≤ u) (hhi : v+2*C*J ≤ hi) (hu : -ε*P ≤ u)
    (U : RowPair m N) (X : (Fin b → Row m) × (Fin b → Row N))
    (hX : X ∈ poolPartitions b k U.1 ×ˢ poolPartitions b l U.2)
    (hfail : ¬ nodePass I c K g L M q J h₀ δ ε P D b (embedParts σ τ U)) :
    let H := nodeStrip σ τ I c K k l h₀ lo hi D
    (∀ i, packedRow X i ∉ nodeAtypical σ τ I c K k l h₀ u v) →
    (univ.filter fun i => packedRow X i ∈ H).card ≤ 1 →
      ∃ i, interiorRejected k l J Hᶜ (packedRow X i) := by
  intro H htyp hone
  have hx := node_packed_slice U X hX
  let R (Z : RowPair m N) := nodeResidual I c K 1 h₀ (embedParts σ τ Z)
  have hr (i : Fin b) : u ≤ R (packedRow X i) ∧ R (packedRow X i) ≤ v := by
    by_contra hn
    exact htyp i (mem_filter.mpr ⟨hx i,hn⟩)
  have bad (Y : Fin b → RowPair m N)
      (hy : ∀ i, Y i ∈ productSlice m N k l ∧ embedParts σ τ (Y i) ∈ D)
      (he : (∑ i, rowRepairCost (packedRow X i) (Y i)) ≤ J) : False := by
    apply hfail
    right
    rw [ite_eq_right (not_lt.mpr hq')]
    exact Or.inr (node_partition_repair σ τ I hin hout c K g L h₀ ε P D hsize hkl U X hX Y hy
      (fun i => hu.trans (hr i).1) (he.trans ((Nat.le_div_iff_mul_le hq).mpr
        (Nat.mul_le_mul_left J hq'))))
  have hgood (i : Fin b) (Y : RowPair m N) (hy : Y ∈ productSlice m N k l)
      (hcost : rowRepairCost (packedRow X i) Y ≤ J) (hn : Y ∉ H) : embedParts σ τ Y ∈ D := by
    by_contra h
    apply hn
    have hdist : |R (packedRow X i)-R Y| ≤ 2*C*J :=
      (node_product_exchange σ τ I hin hout c K h₀ C hC hc _ _ (hx i) hy).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcost) (by positivity))
    exact mem_filter.mpr ⟨hy,h,by
      change lo ≤ R Y ∧ R Y ≤ hi
      constructor <;> linarith only [hlo,hhi,(hr i).1,(hr i).2,(abs_le.mp hdist).1,(abs_le.mp hdist).2]⟩
  have hex : ∃ i, packedRow X i ∈ H := by
    by_contra! hn
    exact bad (packedRow X) (fun i => ⟨hx i,hgood i _ (hx i) (by simp [rowRepairCost]) (hn i)⟩)
      (by simp [rowRepairCost])
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,?_⟩
  intro Y hy hc' hmem
  apply bad (fun j => if j = i then Y else packedRow X j)
  · intro j
    split
    · exact ⟨hy,hgood i Y hy hc' (mem_compl.mp hmem)⟩
    · next h =>
        exact ⟨hx j,hgood j _ (hx j) (by simp [rowRepairCost]) fun hj =>
          h (card_le_one.mp hone j (mem_filter.mpr ⟨mem_univ _,hj⟩) i (mem_filter.mpr ⟨mem_univ _,hi⟩))⟩
  · rw [sum_eq_single i]
    · simpa using hc'
    · intro j _ h
      simp [h,rowRepairCost]
    · simp

end Window.Pairs
