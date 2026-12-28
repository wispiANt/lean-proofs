module

public import Joined.NodePartitionSums

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_repair_floor {n b budget : ℕ} (I : Row n) (c : Fin n → ℝ) (K g L : ℕ)
    (h₀ ε P : ℝ) (D : Family n) (X : Row n)
    (hx : nodeRepair I c K g L h₀ ε P D b budget X) :
    -(b:ℝ)*ε*P ≤ nodeResidual I c K b h₀ X := by
  obtain ⟨R,T,hu,hd,hp,_⟩ := hx
  have he : univ.biUnion R = X := by
    ext x
    simp [hu x]
  rw [← (node_partition_sums I c K h₀ X R he (fun _ _ => hd _ _)).1]
  calc
    _ = ∑ _i : Fin b, -ε*P := by simp; ring
    _ ≤ _ := sum_le_sum fun i _ => (hp i).1.2.2

end Window.Pairs
