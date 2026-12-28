module

public import Joined.WindowMerge.ChronologicalJoint
public import Joined.WindowMerge.ShiftedMixture

@[expose] public section

open MeasureTheory Set Finset
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

theorem chronological_matrix_integral {n : ℕ} (v : Fin n → Fin 3 → ℝ) (κ L R s t : ℝ)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hκ : 0 ≤ κ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (F : (Fin n → Fin 3) → (Fin n → Fin 3) → ℝ) :
    let μ i := startOneTripleMeasure (v i) κ L R
    let E := repeatedStateCoordinates (Fin 3) n
    (∫ x, F (fun i => startOneTripleAStrict (x i) s)
        (fun i => startOneTripleBStrict s (x i) t) ∂Measure.pi μ) =
      ∑ a, ∑ b, repeatedMatrix n (fun i => tripleOrientationJoint (v i) κ s t) a b*F (E a) (E b) := by
  intro μ E
  rw [chronological_joint_integral v κ L R s t hs₁ hs₂ hz₁ hz₂ hκ hu F]
  symm
  refine Fintype.sum_equiv E _ _ fun a => Fintype.sum_equiv E _ _ fun b => ?_
  rw [repeated_matrix_coordinates]

open scoped Classical in
theorem actual_mixed_slot_matrix {n : ℕ}
    (v : Fin (n+1) → Fin 3 → ℝ) (κ L R s t : ℝ)
    (A : (Fin (n+1) → Fin 3) → Prop) (G : (Fin (n+1) → Fin 3) → ℝ)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hκ : 0 ≤ κ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2)) :
    let μ (i : Fin (n+1)) := startOneTripleMeasure (v i) κ L R
    let νᵢ (i : Fin (n+1)) := Measure.pi (fun j : Fin n => μ (i.succAbove j))
    let J := fun i => tripleOrientationJoint (v i) κ s t
    let K := fun i => tripleJumpKernel (v i) κ
    let E := repeatedStateCoordinates (Fin 3) (n+1)
    let F (a : Fin (n+1) → Fin 3) : ℝ := if A a then 1 else 0
    (∑ i, ∫ z, actualMixedKernelSlot i (v i) κ t A G z s ∂νᵢ i) =
      ∑ a, ∑ b, repeatedJumpKernel (n+1) J K a b*F (E a)*G (E b) := by
  intro μ νᵢ J K E F
  rw [jump_pairing_coordinates J K F G]
  apply sum_congr rfl
  intro i _
  let H (a b : Fin n → Fin 3) := ∑ u, ∑ z, K i u z*F (i.insertNth u a)*G (i.insertNth z b)
  have h := chronological_joint_integral (fun j => v (i.succAbove j)) κ L R s t
    hs₁ hs₂ hz₁ hz₂ hκ (fun j => hu _) H
  refine Eq.trans ?_ h
  haveI (i : Fin (n+1)) : IsProbabilityMeasure (μ i) :=
    start_one_triple_probability _ κ L R (hs₁.trans hs₂) hκ (hu i)
  have he : ∀ᵐ x ∂νᵢ i, ∀ j, startOneTripleAStrict (x j) s = startOneTripleA (x j) s := by
    rw [Filter.eventually_all]
    exact fun j => (measurePreserving_eval (fun k => μ (i.succAbove k)) j).quasiMeasurePreserving.ae
      (start_one_triple_A_strict_ae _ κ L R s)
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp only [hx]
  exact (triple_jump_kernel_pairing (v i) (startATestInSlot i F x s)
    (startBTestInSlot i G x t s) κ).symm

open scoped Classical in
theorem actual_mixed_slot_bounds {n : ℕ}
    (v : Fin (n+1) → Fin 3 → ℝ) (κ L R τ s t : ℝ)
    (A B : (Fin (n+1) → Fin 3) → Prop)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hv : ∀ i a, |v i a| ≤ τ)
    (hclip : κ*(|s|+|t|)*(2*τ) ≤ 3/100)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2)) :
    let μ (i : Fin (n+1)) := startOneTripleMeasure (v i) κ L R
    let ν := Measure.pi μ
    let νᵢ (i : Fin (n+1)) := Measure.pi (fun j : Fin n => μ (i.succAbove j))
    let G (y : Fin (n+1) → Fin 3) : ℝ := if B y then 1 else 0
    let p := ∫ x, if A (fun j => startOneTripleAStrict (x j) s) then (1:ℝ) else 0 ∂ν
    let q := ∫ x, G (fun j => startOneTripleBStrict s (x j) t) ∂ν
    let a := p*(1-p)
    let b := q*(1-q)
    |∑ i, ∫ z, actualMixedKernelSlot i (v i) κ t A G z s ∂νᵢ i| ≤
      320*κ*τ*min (Real.sqrt (a*b)) (min (a^(9/17:ℝ)*b^(8/17:ℝ)) (a^(8/17:ℝ)*b^(9/17:ℝ))) := by
  intro μ ν νᵢ G p q a b
  let E := repeatedStateCoordinates (Fin 3) (n+1)
  let J := fun i => tripleOrientationJoint (v i) κ s t
  let f (x : RepeatedStates (Fin 3) (n+1)) := decide (A (E x))
  let g (x : RepeatedStates (Fin 3) (n+1)) := decide (B (E x))
  have hp : p = ∑ x, if f x then repeatedWeight (n+1) (fun i a => ∑ b, J i a b) x else 0 := by
    have h := chronological_matrix_integral v κ L R s t hs₁ hs₂ hz₁ hz₂ hκ hu
      (fun x _ => if A x then 1 else 0)
    refine h.trans (sum_congr rfl ?_)
    intro x _
    rw [← Finset.sum_mul,repeated_matrix_row_marginal]
    simp [f,E,J,mul_ite]
  have hq : q = ∑ y, if g y then repeatedWeight (n+1) (fun i b => ∑ a, J i a b) y else 0 := by
    have h := chronological_matrix_integral v κ L R s t hs₁ hs₂ hz₁ hz₂ hκ hu (fun _ y => G y)
    refine h.trans ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul,repeated_matrix_col_marginal]
    simp [g,G,E,J,mul_ite]
  have h := actual_triple_indicator_jump_three_bounds (n+1) v κ τ s t hκ hτ hv hclip f g
  unfold a b
  rw [hp,hq,actual_mixed_slot_matrix v κ L R s t A G hs₁ hs₂ hz₁ hz₂ hκ hu]
  simpa only [f,g,E,J,G,decide_eq_true_eq] using h
end
end WindowMerge
