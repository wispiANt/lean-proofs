module

public import Joined.NodeDenseRepair
public import Joined.NodeOrder
public import Joined.NodePackedSlice
public import Joined.NodePartitionRepair
public import Joined.NodeProductExchange
public import Joined.NodeSafeShifted

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_single_pass {m N n k l b q : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (c : Fin n → ℝ) (K g L M J : ℕ) (h₀ δ ε P C : ℝ) (D : Family n)
    (hsize : k+l = K+g) (hkl : k ≤ K+L) (hJ : 1 ≤ J) (hq' : q ≤ b)
    (hC : 0 ≤ C) (hc : ∀ x, |c x| ≤ C) (hs : 2*C ≤ ε*P/2)
    (U : RowPair m N)
    (hp : singleRepairable b k l (b/q)
      (acceptedProductSlice σ τ (nodeSafeRows I c K h₀ ε P D) k l) U) :
    nodePass I c K g L M q J h₀ δ ε P D b (embedParts σ τ U) := by
  obtain ⟨X,hX,Y,hY,hone,he⟩ := hp
  right
  rw [ite_eq_right (not_lt.mpr hq')]
  right
  have ht (i : Fin b) : embedParts σ τ (Y i) ∈ nodeSafeRows I c K h₀ ε P D :=
    (mem_filter.mp (hY i).2).2
  apply node_partition_repair σ τ I hin hout c K g L h₀ ε P D hsize hkl U X hX Y
    (fun i => ⟨(hY i).1,(mem_filter.mp (ht i)).1⟩)
  · intro i
    have h := node_product_exchange σ τ I hin hout c K h₀ C hC hc _ _
      (node_packed_slice U X hX i) (hY i).1
    have h₁ := (abs_le.mp h).1
    have h₂ := (mem_filter.mp (ht i)).2
    rw [Nat.cast_ofNat] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (show (rowRepairCost (packedRow X i) (Y i):ℝ) ≤ 1 by
      exact_mod_cast hone i) (by positivity : 0 ≤ 2*C)
    linarith only [h₁,h₂,h₃,hs]
  · exact he.trans (Nat.div_le_div_right (Nat.le_mul_of_pos_left b hJ))

end Window.Pairs
