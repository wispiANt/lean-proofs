module

public import Joined.WindowMerge.InverseNoiseBound

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem matrix_compose_tensor {A B C D E F : Type*} [Fintype B] [Fintype E]
    (T : A → B → ℝ) (U : D → E → ℝ) (V : B → C → ℝ) (W : E → F → ℝ) :
    matrixCompose (matrixTensor T U) (matrixTensor V W) =
      matrixTensor (matrixCompose T V) (matrixCompose U W) := by
  funext a c
  simp only [matrixCompose,matrixTensor,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring

private theorem matrix_compose_add {A B C : Type*} [Fintype B]
    (T : A → B → ℝ) (U V : B → C → ℝ) :
    matrixCompose T (U+V) = matrixCompose T U+matrixCompose T V := by
  funext a c
  simp only [matrixCompose,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem compose_repeated_matrix {A B C : Type*} [Fintype B]
    (n : ℕ) (T : Fin n → A → B → ℝ) (U : Fin n → B → C → ℝ) :
    matrixCompose (repeatedMatrix n T) (repeatedMatrix n U) =
      repeatedMatrix n (fun i => matrixCompose (T i) (U i)) := by
  induction n with
  | zero =>
    letI : Unique (RepeatedStates B 0) := inferInstanceAs (Unique (ULift Unit))
    funext a c
    simp only [repeated_matrix_zero,matrixCompose,one_mul,Fintype.sum_unique]
  | succ n ih =>
    letI : Fintype (RepeatedStates B n × B) :=
      @instFintypeProd (RepeatedStates B n) B (repeatedStatesFintype n) _
    change matrixCompose (matrixTensor (repeatedMatrix n fun i => T i.castSucc) (T (Fin.last n)))
      (matrixTensor (repeatedMatrix n fun i => U i.castSucc) (U (Fin.last n))) = _
    rw [matrix_compose_tensor,ih]
    rfl

/-- The single-coordinate factorization distributes over the sum
of tensor terms in the product jump kernel. -/
theorem compose_repeated_jump_kernel {A B C : Type*} [Fintype B]
    (n : ℕ) (T : Fin n → A → B → ℝ) (U K : Fin n → B → C → ℝ) :
    matrixCompose (repeatedMatrix n T) (repeatedJumpKernel n U K) =
      repeatedJumpKernel n (fun i => matrixCompose (T i) (U i))
        (fun i => matrixCompose (T i) (K i)) := by
  induction n with
  | zero =>
    funext a c
    change (∑ b : RepeatedStates B 0, (1:ℝ)*0) = 0
    simp
  | succ n ih =>
    letI : Fintype (RepeatedStates B n × B) :=
      @instFintypeProd (RepeatedStates B n) B (repeatedStatesFintype n) _
    change matrixCompose (matrixTensor (repeatedMatrix n (fun i => T i.castSucc)) (T (Fin.last n)))
        (matrixTensor (repeatedJumpKernel n (fun i => U i.castSucc) (fun i => K i.castSucc)) (U (Fin.last n)) +
          matrixTensor (repeatedMatrix n (fun i => U i.castSucc)) (K (Fin.last n))) = _
    rw [matrix_compose_add,matrix_compose_tensor,matrix_compose_tensor,ih,compose_repeated_matrix]
    rfl

theorem matrix_compose_apply {A B C : Type*} [Fintype B] [Fintype C]
    (T : A → B → ℝ) (U : B → C → ℝ) (g : C → ℝ) :
    matrixAct (matrixCompose T U) g = matrixAct T (matrixAct U g) := by
  funext a
  simp only [matrixAct,matrixCompose,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end WindowMerge
