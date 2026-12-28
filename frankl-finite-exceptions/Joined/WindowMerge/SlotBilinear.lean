module

public import Joined.WindowMerge.ActualSlotBounds

@[expose] public section

open MeasureTheory
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

def slotBilinear {n : ℕ} (v : Fin n → Fin 3 → ℝ) (κ s t : ℝ)
    (F G : (Fin n → Fin 3) → ℝ) :=
  let E := repeatedStateCoordinates (Fin 3) n
  ∑ a, ∑ b, repeatedJumpKernel n (fun i => tripleOrientationJoint (v i) κ s t)
    (fun i => tripleJumpKernel (v i) κ) a b*F (E a)*G (E b)
theorem slot_bilinear_bound {n : ℕ} (v : Fin n → Fin 3 → ℝ) (κ L R τ s t : ℝ)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hv : ∀ i a, |v i a| ≤ τ)
    (hclip : κ*(|s|+|t|)*(2*τ) ≤ 3/100)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (F G : (Fin n → Fin 3) → ℝ) :
    let ν := Measure.pi (fun i => startOneTripleMeasure (v i) κ L R)
    |slotBilinear v κ s t F G| ≤ 80*κ*τ*
      Real.sqrt (∫ x, (F (fun i => startOneTripleAStrict (x i) s))^2 ∂ν)*
      Real.sqrt (∫ x, (G (fun i => startOneTripleBStrict s (x i) t))^2 ∂ν) := by
  intro ν
  let E := repeatedStateCoordinates (Fin 3) n
  let f := F ∘ E
  let g := G ∘ E
  let J := fun i => tripleOrientationJoint (v i) κ s t
  let K := fun i => tripleJumpKernel (v i) κ
  let μ := fun i a => ∑ b, J i a b
  let ξ := fun i b => ∑ a, J i a b
  let U := repeatedWeight n μ
  let V := repeatedWeight n ξ
  obtain ⟨_,_,_,_,hμ,hξ⟩ := actual_triple_orientation_geometry n v κ τ s t hκ hv hclip
  have hμ₀ (i a) : 0 ≤ μ i a := (by norm_num : (0:ℝ) ≤ 1/4).trans (hμ i a)
  have hξ₀ (i a) : 0 ≤ ξ i a := (by norm_num : (0:ℝ) ≤ 1/4).trans (hξ i a)
  have hU : ∀ a, 0 < U a := repeated_weight_pos n μ
    (fun i a => (by norm_num : (0:ℝ) < 1/4).trans_le (hμ i a))
  have hV : ∀ a, 0 < V a := repeated_weight_pos n ξ
    (fun i a => (by norm_num : (0:ℝ) < 1/4).trans_le (hξ i a))
  have hU₀ (a) := (hU a).le
  have hV₀ (a) := (hV a).le
  have hf : Real.sqrt (∫ x, (F (fun i => startOneTripleAStrict (x i) s))^2 ∂ν) =
      vectorL2 (weightTest U f) := by
    rw [vector_weight_test U f hU₀,finiteMarginalL2]
    apply congrArg Real.sqrt
    refine (chronological_matrix_integral v κ L R s t hs₁ hs₂ hz₁ hz₂ hκ hu
      (fun a _ => (F a)^2)).trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul,repeated_matrix_row_marginal]
    rfl
  have hg : Real.sqrt (∫ x, (G (fun i => startOneTripleBStrict s (x i) t))^2 ∂ν) =
      vectorL2 (weightTest V g) := by
    rw [vector_weight_test V g hV₀,finiteMarginalL2]
    apply congrArg Real.sqrt
    refine (chronological_matrix_integral v κ L R s t hs₁ hs₂ hz₁ hz₂ hκ hu
      (fun _ b => (G b)^2)).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul,repeated_matrix_col_marginal]
    rfl
  have h := actual_triple_product_jump_L2 n v κ τ s t hκ hτ hv hclip (weightTest V g)
  dsimp only at h
  rw [repeated_jump_normalized_joint n J K μ ξ hμ₀ hξ₀] at h
  have he := weighted_joint_pairing U V (repeatedJumpKernel n J K) f g hU₀ hV₀
    (fun a b hab => False.elim (hab.elim (hU a).ne' (hV b).ne'))
  rw [hf,hg,mul_right_comm (80*κ*τ)]
  change |∑ a, ∑ b, repeatedJumpKernel n J K a b*f a*g b| ≤ _
  rw [← he]
  exact (vector_dot_abs_le _ _).trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))
end
end WindowMerge
