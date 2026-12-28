module

public import Joined.WindowMerge.NoiseComposition

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- The normalized product jump operator has an L² to L^(17/8)
bound uniform in the number of triples. Each input is a normalized
coordinate matrix, and the left weights determine the output norm. -/
theorem repeated_jump_hypercontractive {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (n : ℕ) (w : Fin n → A → ℝ) (v : Fin n → B → ℝ)
    (T K : Fin n → A → B → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (hw : ∀ i a, 1/4 ≤ w i a) (hm : ∀ i, ∑ a, w i a = 1)
    (hv : ∀ i, vectorEnergy (v i) = 1)
    (hT : ∀ i, matrixPreservesMean (T i) (fun a => Real.sqrt (w i a)) (v i))
    (hK : ∀ i, matrixAnnihilatesMean (K i) (fun a => Real.sqrt (w i a)) (v i))
    (hcent : ∀ i g, vectorDot g (v i) = 0 → vectorL2 (matrixAct (T i) g) ≤ (3/5)*vectorL2 g)
    (hjump : ∀ i g, vectorL2 (matrixAct (K i) g) ≤ E*vectorL2 g)
    (f : RepeatedStates B n → ℝ) :
    let W := repeatedWeight n w
    let g := unweightTest W (matrixAct (repeatedJumpKernel n T K) f)
    (∑ a, W a*|g a|^(17/8:ℝ))^(16/17:ℝ) ≤ (5*E)^2*vectorEnergy f := by
  let u (i : Fin n) (a : A) := Real.sqrt (w i a)
  let N (i : Fin n) := normalizedFiniteNoise (w i)
  let T' (i : Fin n) := rescaledConditional (T i) (u i) (v i) (5/4)
  let K' (i : Fin n) (a : A) (b : B) := (5/4)*K i a b
  have hw₀ (i : Fin n) (a : A) : 0 ≤ w i a := (by norm_num : (0:ℝ) ≤ 1/4).trans (hw i a)
  have hu (i : Fin n) : vectorEnergy (u i) = 1 := by
    simp only [u,vectorEnergy,Real.sq_sqrt (hw₀ _ _),hm]
  have hT' (i : Fin n) := rescaled_conditional_contraction (T i) (u i) (v i)
    (5/4) (3/5) (by norm_num) (by norm_num) (by norm_num) (hu i) (hv i) (hT i) (hcent i)
  have hScale (i : Fin n) (f : B → ℝ) (a : A) :
      matrixAct (K' i) f a = (5/4)*matrixAct (K i) f a := by
    simp only [matrixAct,K',mul_assoc,← Finset.mul_sum]
  have hK' (i : Fin n) : matrixAnnihilatesMean (K' i) (u i) (v i) := by
    constructor
    · funext a
      rw [hScale,(hK i).1,Pi.zero_apply,mul_zero]
    · intro g
      unfold vectorDot
      simp only [hScale,mul_assoc,← Finset.mul_sum]
      change (5/4)*vectorDot (matrixAct (K i) g) (u i) = 0
      rw [(hK i).2,mul_zero]
  have hbound (i : Fin n) (g : B → ℝ) :
      vectorL2 (matrixAct (K' i) g) ≤ (5/4)*E*vectorL2 g := by
    have hh := mul_le_mul_of_nonneg_left (hjump i g) (by norm_num : 0 ≤ (5/4:ℝ))
    have he : vectorL2 (matrixAct (K' i) g) = (5/4)*vectorL2 (matrixAct (K i) g) := by
      simp only [vectorL2,vectorEnergy,hScale,mul_pow,← Finset.mul_sum,
        Real.sqrt_mul (sq_nonneg (5/4:ℝ)),Real.sqrt_sq (by norm_num : 0 ≤ (5/4:ℝ))]
    exact (he.trans_le hh).trans_eq (by ring)
  let F := matrixAct (repeatedJumpKernel n T' K') f
  have hL2 : vectorL2 F ≤ (5*E)*vectorL2 f := by
    have h := repeated_jump_kernel_bound ((5/4)*E) (3/4) (by positivity) (by norm_num) (by norm_num)
      n T' K' u v hu hv (fun i => (hT' i).1) hK'
      (fun i => (hT' i).2.1) (fun i g hg => by norm_num at hT' ⊢; exact (hT' i).2.2 g hg) hbound f
    exact h.trans_eq (by ring)
  have he₁ : (fun i => matrixCompose (N i) (T' i)) = T := by
    funext i
    exact (normalized_noise_factor_ops (w i) (v i) (T i) (K i) (hw₀ i) (hm i) (hT i) (hK i)).1
  have he₂ : (fun i => matrixCompose (N i) (K' i)) = K := by
    funext i
    exact (normalized_noise_factor_ops (w i) (v i) (T i) (K i) (hw₀ i) (hm i) (hT i) (hK i)).2
  have he : matrixAct (repeatedJumpKernel n T K) f =
      matrixAct (repeatedMatrix n N) F := by
    rw [← matrix_compose_apply]
    congr 1
    rw [compose_repeated_jump_kernel,he₁,he₂]
  change (∑ a, repeatedWeight n w a*|unweightTest (repeatedWeight n w)
    (matrixAct (repeatedJumpKernel n T K) f) a|^(17/8:ℝ))^(16/17:ℝ) ≤ _
  rw [he]
  exact (normalized_product_noise_power n w hw hm F).trans
    ((vector_energy_bound_iff _ _ _ (by positivity : 0 ≤ 5*E)).1 hL2)

end
end WindowMerge
