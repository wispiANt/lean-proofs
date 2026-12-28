module

public import Joined.NodeEvalUpper
public import Joined.NodeRootSplit

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_root_witness {m N n : ℕ} (A : ArtificialOrder m N n) (F : Row n)
    (a b : ℕ) (p u : AdjacentRankCap) :
    ∃ π : OrderPair m N,
      let x := artificialCappedBlock A F a p true π 0 0
      let y := artificialCappedBlock A F b u true (nodeReverse π) 0 0
      nodeEval A F a p (fun i => (i:ℝ)) + nodeEval A F b u (fun i => (i:ℝ)) ≤ ((x+y:ℤ):ℝ) ∧
        x+y ≤ ((a+b:ℕ):ℤ)*A.L := by
  let f (π : OrderPair m N) := artificialCappedBlock A F a p true π 0 0
  let g (π : OrderPair m N) := artificialCappedBlock A F b u true π 0 0
  let rev : Equiv.Perm (OrderPair m N) :=
    Function.Involutive.toPerm (@nodeReverse m N) (by
      intro x;ext <;> simp [nodeReverse])
  have hr : (𝔼 π, (g π:ℝ)) = 𝔼 π, (g (nodeReverse π):ℝ) := by
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card]
    exact congrArg (fun z : ℝ => z / (univ : Finset (OrderPair m N)).card)
      (Equiv.sum_comp rev (fun x => (g x:ℝ))).symm
  obtain ⟨π,_,hπ⟩ := exists_max_image univ (fun x => f x+g (nodeReverse x)) univ_nonempty
  refine ⟨π,?_⟩
  intro x y
  constructor
  · have h := add_le_add (node_eval_upper A F a p) (node_eval_upper A F b u)
    change _ ≤ (𝔼 π, (f π:ℝ)) + (𝔼 π, (g π:ℝ)) at h
    rw [hr,← expect_add_distrib] at h
    refine h.trans ?_
    refine le_trans (expect_le_expect (g := fun _ => ((x+y:ℤ):ℝ)) ?_) (expect_const univ_nonempty _).le
    intro ρ hρ
    exact_mod_cast hπ ρ hρ
  · have hu : x ≤ (a:ℤ)*A.L := (artificial_capped_block_bounds A F a p true π 0 0).2
    have hv : y ≤ (b:ℤ)*A.L := (artificial_capped_block_bounds A F b u true (nodeReverse π) 0 0).2
    rw [Nat.cast_add,add_mul];exact add_le_add hu hv

end Window.Pairs
