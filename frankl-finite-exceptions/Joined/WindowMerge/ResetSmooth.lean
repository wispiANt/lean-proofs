module

public import Joined.WindowMerge.KernelAveraging
public import Joined.WindowMerge.PaddedEnergy
public import Joined.WindowMerge.SmoothChronological

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

set_option maxHeartbeats 1400000 in
theorem reset_smooth_kernel {P Λ : Type*} [Fintype P] [Fintype Λ]
    [DecidableEq P] [DecidableEq Λ] [Nonempty (P ≃ Λ)]
    (v : Λ → ℝ) (τ d l c L R s t : ℝ) (hτ : 0 ≤ τ) (hd : 0 < d) (hc₀ : 0 < c) (hl : c*d ≤ l)
    (hv : ∀ i, |v i| ≤ τ) (hc : ∑ i, v i = 0)
    (hn : d * (∑ i, (v i)^2) = (Fintype.card Λ : ℝ)-1) (hN : 6 ≤ Fintype.card Λ)
    (slot : ∀ n : Fin (⌊l+l⌋₊+1), Fin n.val × Fin 3 ↪ P)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hclip : d/l*(|s|+|t|)*(2*τ) ≤ 3/100)
    (hu : ∀ n (p : P ≃ Λ) i, ∀ e : StartLetters,
      0 ≤ startUnmarkedMass (paddedScores (slot n) p v i) (d/l) L R (e 0) (e 1) (e 2))
    (g : ℝ → ℝ) (hg : Differentiable ℝ g) (M D : ℝ)
    (hM : ∀ t, |deriv g t| ≤ M) (hD : ∀ x y, |deriv g x-deriv g y| ≤ D*|x-y|)
    (hM₀ : 0 ≤ M) (hD₀ : 0 ≤ D)
    (a b : Fin (⌊l+l⌋₊+1) → (P ≃ Λ) → ℝ) :
    let V n p := paddedScores (slot n) p v
    let ν n p := Measure.pi (fun i => startOneTripleMeasure (V n p i) (d/l) L R)
    let A n p := slotScore (V n p) (a n p)
    let B n p := slotScore (V n p) (b n p)
    |(∑ n, resetCountMass l n*(𝔼 p, slotBilinear (V n p) (d/l) s t (g ∘ A n p) (g ∘ B n p))) -
      d*tripleMean v*(∑ n, resetCountMass l n*(𝔼 p,
        ∫ x, deriv g (A n p (fun i => startOneTripleAStrict (x i) s)) *
          deriv g (B n p (fun i => startOneTripleBStrict s (x i) t)) ∂ν n p))| ≤
      (192*D*M+Real.sqrt (9312/c)*M^2)*τ^2 := by
  intro V ν A B
  let I := Fin (⌊l+l⌋₊+1)
  let K (n : I) p := slotBilinear (V n p) (d/l) s t (g ∘ A n p) (g ∘ B n p)
  let C (n : I) (p : P ≃ Λ) := d/l*(∑ i, orientationCubic (fun j => v (p (slot n (i,j)))))
  let Q (n : I) p := ∫ x, deriv g (A n p (fun i => startOneTripleAStrict (x i) s)) *
      deriv g (B n p (fun i => startOneTripleBStrict s (x i) t)) ∂ν n p
  let E (n : I) p := ∑ i, ∑ j, (V n p i j)^2
  have hl₀ : 0 < l := (mul_pos hc₀ hd).trans_le hl
  have hκ : 0 ≤ d/l := by positivity
  have hV (n : I) p i j : |V n p i j| ≤ τ := by
    cases i using Fin.cases with
    | zero => simpa [V,paddedScores] using hτ
    | succ i => simpa [V,paddedScores] using hv (p (slot n (i,j)))
  have hC (n : I) (p : P ≃ Λ) : d/l*∑ i, orientationCubic (V n p i) = C n p := by
    have hz : orientationCubic (fun _ => 0) = 0 := by simp [orientationCubic,cubicMergeTerm]
    simp only [V,paddedScores,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hz,zero_add,C]
  have hK (n : I) (p : P ≃ Λ) : |K n p-C n p*Q n p| ≤ 32*(d/l)*D*M*τ^2*E n p := by
    rw [← hC]
    exact smooth_chronological_kernel (V n p) (d/l) L R τ s t hs₁ hs₂ hz₁ hz₂ hκ hτ
      (hV n p) hclip (hu n p) g hg M D (a n p) (b n p) hM hD hM₀ hD₀
  have hQ (n : I) (p : P ≃ Λ) : |Q n p| ≤ M^2 := by
    haveI (i : Fin (n.val+1)) : IsProbabilityMeasure (startOneTripleMeasure (V n p i) (d/l) L R) :=
      start_one_triple_probability _ _ _ _ (hs₁.trans hs₂) hκ (hu n p i)
    haveI : IsProbabilityMeasure (ν n p) := by unfold ν; infer_instance
    exact integral_product_bound (ν n p)
      (fun x => deriv g (A n p (fun i => startOneTripleAStrict (x i) s)))
      (fun x => deriv g (B n p (fun i => startOneTripleBStrict s (x i) t))) M
      (fun _ => hM _) (fun _ => hM _)
  refine (average_kernel_error (resetCountMass l) (reset_count_mass_nonneg l hl₀.le)
    (reset_count_mass_sum l) K C Q E (d*tripleMean v) (32*(d/l)*D*M*τ^2) (M^2)
    (6*l/d) (9312/c*τ^4) (by positivity) (sq_nonneg _) hK hQ
    (reset_padded_energy v d l hd hl₀.le hn slot)
    (reset_cubic_fourth_order v τ d l c hτ hd hc₀ hl hv hc hn hN slot)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ 9312/c),show τ^4 = (τ^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _)]
  field_simp
  ring
end
end WindowMerge
