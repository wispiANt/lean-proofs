module

public import Joined.NodeGreedyBounds

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_greedy_ranks {m N n : ℕ} (A : ArtificialOrder m N n) (R S : Row n)
    (a b : ℕ) (p t : AdjacentRankCap) (π : GreedyOrderPair m N) (z : ℤ)
    (hl : A.lo (a+b) ≤ z) (hg : z ≤ nodeGreedy A R S a b p t π) :
    ∃ i j : ℤ, i+j = z ∧
      (A.lo a ≤ i ∧ i ≤ artificialCappedBlock A R a p π.1.1 π.2 0 0) ∧
      (A.lo b ≤ j ∧ j ≤ artificialCappedBlock A S b t π.1.2 π.2
        (((a*A.K:ℕ):ℤ)+i).toNat (((a*A.g-R.card:ℕ):ℤ)-i).toNat) := by
  let x := artificialCappedBlock A R a p π.1.1 π.2 0 0
  have hx : A.lo a ≤ x := (artificial_capped_block_bounds ..).1
  rw [show A.lo (a+b) = A.lo a + A.lo b by unfold ArtificialOrder.lo; push_cast; ring] at hl
  by_cases h : x+A.lo b ≤ z
  · refine ⟨x,z-x,by omega,⟨hx,le_rfl⟩,by omega,?_⟩
    exact sub_le_iff_le_add'.mpr hg
  · refine ⟨z-A.lo b,A.lo b,by omega,⟨by omega,show z-A.lo b ≤ x by omega⟩,
      le_rfl,(artificial_capped_block_bounds ..).1⟩

end Window.Pairs
