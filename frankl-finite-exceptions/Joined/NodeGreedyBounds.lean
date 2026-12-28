module

public import Joined.NodeEvalParent

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodeGreedy {m N n : ℕ} (A : ArtificialOrder m N n) (R S : Row n) (a b : ℕ)
    (p q : AdjacentRankCap) (x : GreedyOrderPair m N) : ℤ :=
  let i := artificialCappedBlock A R a p x.1.1 x.2 0 0
  i + artificialCappedBlock A S b q x.1.2 x.2
    (((a*A.K : ℕ) : ℤ)+i).toNat (((a*A.g-R.card : ℕ) : ℤ)-i).toNat

def nodeReplace {m N n : ℕ} (A : ArtificialOrder m N n) (q b : ℕ) (J G : ℤ) : ℤ :=
  if q ≤ b ∧ J < -A.hi b then A.lo b else G

theorem node_greedy_bounds {m N n : ℕ} (A : ArtificialOrder m N n) (R S : Row n) (a b q : ℕ)
    (p t : AdjacentRankCap) (x : GreedyOrderPair m N) :
    let J := nodeRaw A (R ∪ S) (a+b) x.2
    let G := nodeGreedy A R S a b p t x
    let V := nodeReplace A q (a+b) J G
    J ∈ Icc (A.lo (a+b)) (A.hi (a+b)) ∧ V ∈ Icc (A.lo (a+b)) (A.hi (a+b)) ∧
      V ≤ G ∧ G ≤ A.hi (a+b) := by
  intro J G V
  have hj : J ∈ Icc (A.lo (a+b)) (A.hi (a+b)) :=
    mem_Icc.mpr (lastPassing_bounds (artificial_clip_ordered A (a+b)) _)
  have hg : A.lo (a+b) ≤ G ∧ G ≤ A.hi (a+b) := by
    let i := artificialCappedBlock A R a p x.1.1 x.2 0 0
    have h₁ := artificial_capped_block_bounds A R a p x.1.1 x.2 0 0
    have h₂ := artificial_capped_block_bounds A S b t x.1.2 x.2
      (((a*A.K : ℕ) : ℤ)+i).toNat (((a*A.g-R.card : ℕ) : ℤ)-i).toNat
    rw [show A.lo (a+b) = A.lo a+A.lo b by unfold ArtificialOrder.lo; push_cast; ring,
      show A.hi (a+b) = A.hi a+A.hi b by unfold ArtificialOrder.hi; push_cast; ring]
    exact ⟨add_le_add h₁.1 h₂.1,add_le_add h₁.2 h₂.2⟩
  refine ⟨hj,?_,?_,hg.2⟩
  · unfold V nodeReplace
    split
    · exact left_mem_Icc.mpr (artificial_clip_ordered A (a+b))
    · exact mem_Icc.mpr hg
  · unfold V nodeReplace
    split
    · exact hg.1
    · exact le_rfl

end Window.Pairs
