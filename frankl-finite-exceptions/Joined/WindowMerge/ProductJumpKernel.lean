module

public import Joined.WindowMerge.StartTensorIterate

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

def matrixAnnihilatesMean {A B : Type*} [Fintype A] [Fintype B]
    (K : A → B → ℝ) (u : A → ℝ) (v : B → ℝ) : Prop :=
  matrixAct K v = 0 ∧ ∀ g, vectorDot (matrixAct K g) u = 0

def repeatedJumpKernel {A B : Type*} (n : ℕ) (T K : Fin n → A → B → ℝ) :
    RepeatedStates A n → RepeatedStates B n → ℝ :=
  Nat.rec (motive := fun n => (Fin n → A → B → ℝ) → (Fin n → A → B → ℝ) →
    RepeatedStates A n → RepeatedStates B n → ℝ)
    (fun _ _ _ _ => 0)
    (fun n smaller T K =>
      matrixTensor (smaller (fun i => T i.castSucc) (fun i => K i.castSucc)) (T (Fin.last n)) +
        matrixTensor (repeatedMatrix n (fun i => T i.castSucc)) (K (Fin.last n))) n T K

private theorem matrixAct_add_left {A B : Type*} [Fintype B]
    (C D : A → B → ℝ) (f : B → ℝ) :
    matrixAct (C+D) f = matrixAct C f+matrixAct D f := by
  funext a
  simp [matrixAct,add_mul,Finset.sum_add_distrib]

private theorem jump_pspace {A B : Type*} [Fintype A] [Fintype B]
    (T K : A → B → ℝ) (u : A → ℝ) (v : B → ℝ)
    (hT : matrixPreservesMean T u v) (hK : matrixAnnihilatesMean K u v) :
    matrixPreservesMean (T-K) u v := by
  constructor
  · rw [matrix_act_sub_left,hT.1,hK.1,sub_zero]
  · intro g
    rw [matrix_act_sub_left]
    have h : vectorDot (matrixAct T g-matrixAct K g) u =
        vectorDot (matrixAct T g) u-vectorDot (matrixAct K g) u := by
      simp only [vectorDot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    rw [h,hT.2,hK.2,sub_zero]

/-- The sum of one-coordinate jump operators among independent
conditional expectation operators is bounded uniformly in the number
of coordinates. Each jump kills constants on both sides. -/
theorem repeated_jump_kernel_bound {A B : Type*} [Fintype A] [Fintype B]
    (E rho : ℝ) (hE : 0 ≤ E) (hrho : 0 ≤ rho) (hrho₁ : rho < 1)
    (n : ℕ) (T K : Fin n → A → B → ℝ) (u : Fin n → A → ℝ) (v : Fin n → B → ℝ)
    (hu : ∀ i, vectorEnergy (u i) = 1) (hv : ∀ i, vectorEnergy (v i) = 1)
    (hT : ∀ i, matrixPreservesMean (T i) (u i) (v i))
    (hK : ∀ i, matrixAnnihilatesMean (K i) (u i) (v i))
    (hTbound : ∀ i f, vectorL2 (matrixAct (T i) f) ≤ vectorL2 f)
    (hTcent : ∀ i f, vectorDot f (v i) = 0 → vectorL2 (matrixAct (T i) f) ≤ rho*vectorL2 f)
    (hKbound : ∀ i f, vectorL2 (matrixAct (K i) f) ≤ E*vectorL2 f)
    (f : RepeatedStates B n → ℝ) :
    vectorL2 (matrixAct (repeatedJumpKernel n T K) f) ≤ (E/(1-rho))*vectorL2 f := by
  let P := E/(1-rho)
  have hden : 0 < 1-rho := sub_pos.mpr hrho₁
  have hP : 0 ≤ P := div_nonneg hE hden.le
  have he : P*rho+E = P := by
    dsimp only [P]
    field_simp
    <;> ring
  induction n with
  | zero =>
    change vectorL2 (fun _ : RepeatedStates A 0 => ∑ x : RepeatedStates B 0, (0:ℝ)*f x) ≤ _
    simp only [zero_mul,Finset.sum_const_zero,vectorL2,vectorEnergy,zero_pow two_ne_zero,Real.sqrt_zero]
    exact mul_nonneg hP (Real.sqrt_nonneg _)
  | succ n ih =>
    let U := repeatedMatrix n (fun i => T i.castSucc)
    let D := repeatedJumpKernel n (fun i => T i.castSucc) (fun i => K i.castSucc)
    let k := Fin.last n
    have hD : ∀ g, vectorL2 (matrixAct D g) ≤ P*vectorL2 g :=
      ih (fun i => T i.castSucc) (fun i => K i.castSucc) (fun i => u i.castSucc)
        (fun i => v i.castSucc) (fun i => hu i.castSucc) (fun i => hv i.castSucc)
        (fun i => hT i.castSucc) (fun i => hK i.castSucc) (fun i => hTbound i.castSucc)
        (fun i => hTcent i.castSucc) (fun i => hKbound i.castSucc)
    have hU : ∀ g, vectorL2 (matrixAct U g) ≤ vectorL2 g :=
      repeated_matrix_contraction n _ (fun i => hTbound i.castSucc)
    have heD : U+D-U = D := by abel
    have heK : T k-(T k-K k) = K k := by abel
    have h := matrix_tensor_perturbation (U+D) U (T k) (T k-K k) (u k) (v k) P E rho hP hE hrho
      (hu k) (hv k) (hT k) (jump_pspace (T k) (K k) _ _ (hT k) (hK k))
      (by rw [heD]; exact hD) hU (hTcent k) (by rw [heK]; exact hKbound k) f
    rw [@matrix_tensor_sub_act (RepeatedStates A n) (RepeatedStates B n) A B
      (repeatedStatesFintype n) _ (U+D) U (T k) (T k-K k) f,heD,heK,he,max_self] at h
    have hs := @matrixAct_add_left (RepeatedStates A n × A) (RepeatedStates B n × B)
      (@instFintypeProd (RepeatedStates B n) B (repeatedStatesFintype n) _)
      (matrixTensor D (T k)) (matrixTensor U (K k)) f
    rw [← hs] at h
    change vectorL2 (matrixAct (matrixTensor D (T k)+matrixTensor U (K k)) f) ≤ P*vectorL2 f
    exact h

end
end WindowMerge
