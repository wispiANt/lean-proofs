module

public import Joined.WindowMerge.ActualTripleMixed
public import Joined.WindowMerge.ChronologicalOrientation
public import Joined.WindowMerge.JumpCoordinates

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

private theorem remaining_letter (e : StartLetters) :
    e 2 = orientationOutside (e 0) (e 1) := by
  have h : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z → z = orientationOutside x y := by decide
  exact h _ _ _ (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))

theorem chronological_joint_entry (v : Fin 3 → ℝ) (κ s t : ℝ) (a b : Fin 3) :
    (∑ e : StartLetters, if e 0 = a ∧ e 1 = b then
      mergeOrientationMass κ s (s+t) (v (e 0)) (v (e 1)) (v (e 2)) else 0) =
      tripleOrientationJoint v κ s t a b := by
  by_cases hab : a = b
  · subst b
    rw [tripleOrientationJoint,ite_eq_left rfl]
    apply Finset.sum_eq_zero
    intro e _
    exact ite_eq_right (fun h => (by decide : (0:Fin 3) ≠ 1) (e.injective (h.1.trans h.2.symm)))
  let r := Equiv.swap 0 a
  let f := r.trans (Equiv.swap (r 1) b)
  have hf : f 0 = a := by
    have he : r 0 = a := Equiv.swap_apply_left _ _
    change Equiv.swap (r 1) b (r 0) = a
    rw [Equiv.swap_apply_of_ne_of_ne (r.injective.ne (by decide)) (he.symm ▸ hab)]
    exact he
  have hg : f 1 = b := Equiv.swap_apply_left _ _
  rw [Finset.sum_eq_single f,ite_eq_left (And.intro hf hg),remaining_letter,hf,hg,
    tripleOrientationJoint,ite_eq_right hab]
  · intro e _ hne
    apply ite_eq_right
    intro he
    apply hne
    have h₀ := he.1.trans hf.symm
    have h₁ := he.2.trans hg.symm
    have h₂ : e 2 = f 2 := by rw [remaining_letter,remaining_letter f,h₀,h₁]
    apply Equiv.ext
    intro j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · exact h₀
    · exact h₁
    exact h₂
  · simp

theorem chronological_joint_integral {n : ℕ} (v : Fin n → Fin 3 → ℝ) (κ L R s t : ℝ)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hκ : 0 ≤ κ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (F : (Fin n → Fin 3) → (Fin n → Fin 3) → ℝ) :
    let μ i := startOneTripleMeasure (v i) κ L R
    (∫ x, F (fun i => startOneTripleAStrict (x i) s)
        (fun i => startOneTripleBStrict s (x i) t) ∂Measure.pi μ) =
      ∑ a, ∑ b, (∏ i, tripleOrientationJoint (v i) κ s t (a i) (b i))*F a b := by
  intro μ
  haveI (i : Fin n) : IsProbabilityMeasure (μ i) :=
    start_one_triple_probability _ κ L R (hs₁.trans hs₂) hκ (hu i)
  let U (x : Fin n → StartOneTriple) := ((fun i => startOneTripleAStrict (x i) s),
    (fun i => startOneTripleBStrict s (x i) t))
  have hU : Measurable U :=
    (Measurable.of_eval fun i => (start_A_strict_measurable s).comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => (start_B_strict_measurable s t).comp (measurable_pi_apply i))
  let G (p : (Fin n → Fin 3) × (Fin n → Fin 3)) := F p.1 p.2
  have hG : Integrable G ((Measure.pi μ).map U) := Integrable.of_finite
  change (∫ x, G (U x) ∂Measure.pi μ) = _
  rw [← integral_map hU.aemeasurable (measurable_of_finite G).aestronglyMeasurable,
    integral_fintype hG,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have he : U ⁻¹' {(a,b)} = {x | ∀ i, startOneTripleAStrict (x i) s = a i ∧
      startOneTripleBStrict s (x i) t = b i} := by
    ext x
    simp [U,funext_iff,forall_and]
  have ha := strict_chronological_product_atoms n v κ L R s t hs₁ hs₂ hz₁ hz₂ hκ hu a b
  simp only [chronological_joint_entry] at ha
  rw [smul_eq_mul,measureReal_def,Measure.map_apply hU (measurableSet_singleton _),he]
  exact congrArg (· * F a b) ha
end
end WindowMerge
