module

public import Joined.WindowMerge.OrientationCubic

@[expose] public section

open MeasureTheory Finset
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

set_option maxHeartbeats 1100000 in
theorem smooth_chronological_kernel {n : ℕ} (v : Fin (n+1) → Fin 3 → ℝ)
    (κ L R τ s t : ℝ) (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hv : ∀ i a, |v i a| ≤ τ)
    (hclip : κ*(|s|+|t|)*(2*τ) ≤ 3/100)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (g : ℝ → ℝ) (hg : Differentiable ℝ g) (M D a b : ℝ)
    (hM : ∀ t, |deriv g t| ≤ M) (hD : ∀ x y, |deriv g x-deriv g y| ≤ D*|x-y|)
    (hM₀ : 0 ≤ M) (hD₀ : 0 ≤ D) :
    let ν := Measure.pi (fun i => startOneTripleMeasure (v i) κ L R)
    let A := slotScore v a
    let B := slotScore v b
    let C := κ*∑ i, orientationCubic (v i)
    |slotBilinear v κ s t (g ∘ A) (g ∘ B) -
      C*(∫ x, deriv g (A (fun i => startOneTripleAStrict (x i) s)) *
        deriv g (B (fun i => startOneTripleBStrict s (x i) t)) ∂ν)| ≤
      32*κ*D*M*τ^2*(∑ i, ∑ j, (v i j)^2) := by
  intro ν A B C
  let F := g ∘ A
  let G := g ∘ B
  let f := deriv g ∘ A
  let h := deriv g ∘ B
  let J := fun i => tripleOrientationJoint (v i) κ s t
  let K := fun i => tripleJumpKernel (v i) κ
  let T := ∑ x : Fin (n+1) → Fin 3, ∑ y : Fin (n+1) → Fin 3, (∏ i, J i (x i) (y i))*f x*h y
  obtain ⟨hJ,_,_,hm,_,_⟩ := actual_triple_orientation_geometry _ v κ τ s t hκ hv hclip
  have he : (∫ x, deriv g (A (fun i => startOneTripleAStrict (x i) s)) *
      deriv g (B (fun i => startOneTripleBStrict s (x i) t)) ∂ν) = T := by
    refine (chronological_joint_integral v κ L R s t hs₁ hs₂ hz₁ hz₂ hκ hu
      (fun x y => f x*h y)).trans ?_
    simp only [T,J,mul_assoc]
  rw [he]
  change |slotBilinear v κ s t F G-C*T| ≤ _
  unfold slotBilinear C
  rw [jump_pairing_coordinates J K F G,mul_sum _ _ κ,Finset.sum_mul,← sum_sub_distrib,
    mul_sum _ _ (32*κ*D*M*τ^2)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  let J' (j : Fin n) := J (i.succAbove j)
  let P (x y : Fin n → Fin 3) := ∏ j, J' j (x j) (y j)
  let X (x y : Fin n → Fin 3) :=
    ∑ u, ∑ w, K i u w*F (i.insertNth u x)*G (i.insertNth w y)
  let Z (x y : Fin n → Fin 3) :=
    ∑ u, ∑ w, J i u w*f (i.insertNth u x)*h (i.insertNth w y)
  let c := κ*orientationCubic (v i)
  have hT : T = ∑ x, ∑ y, P x y*Z x y := by
    have hh := jump_slot_sum i J J f h
    simp only [ite_self] at hh
    exact hh
  have hP (x y) : 0 ≤ P x y := prod_nonneg fun j _ => hJ _ _ _
  have hmass : ∑ x, ∑ y, P x y = 1 := actual_joint_product_mass J' (fun _ => hm _)
  let E := 32*κ*D*M*τ^2*(∑ j, (v i j)^2)
  have hslot (x y) : |X x y-c*Z x y| ≤ E := by
    let a' := slotScore (fun j => v (i.succAbove j)) a x
    let b' := slotScore (fun j => v (i.succAbove j)) b y
    have hp (u w) := smooth_orientation_pairing (v i) κ τ hκ hτ (hv i)
      g hg M D a' b' hM hD hM₀ hD₀ u w
    have hz := joint_average_error (J i)
      (fun u w => deriv g (a'+v i u)*deriv g (b'+v i w))
      (∑ u, ∑ w, K i u w*g (a'+v i u)*g (b'+v i w)) c E (hJ i) (hm i) hp
    simpa only [X,Z,f,h,F,G,A,B,Function.comp_apply,slot_score_insert,a',b',mul_assoc] using hz
  change |(∑ x, ∑ y, P x y*X x y)-c*T| ≤ E
  rw [hT,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ x, ∑ y, P x y*E) ?_ ?_)
  · apply sum_le_sum
    intro x _
    rw [mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [mul_left_comm c,← mul_sub,abs_mul,abs_of_nonneg (hP x y)]
    exact mul_le_mul_of_nonneg_left (hslot x y) (hP x y)
  simp only [← sum_mul,hmass,one_mul,le_refl]
end
end WindowMerge
