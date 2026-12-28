module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Joined.WindowMerge.ChronologicalOrientation
public import Joined.WindowMerge.TripleOrientationAveraging

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- The orientation of one chronological triple after the two fixed reads. -/
def strictReadOrientation (s t : ℝ) (x : StartOneTriple) : StartLetters :=
  if x.2.1 = tripleSecond ∧ x.2.2 < s then (Equiv.swap tripleFirst tripleSecond).trans x.1
  else if x.2.1 = tripleThird ∧ x.2.2 < s+t then (Equiv.swap tripleSecond tripleThird).trans x.1
  else x.1

theorem strict_read_orientation_measurable (s t : ℝ) :
    Measurable (strictReadOrientation s t) := by
  unfold strictReadOrientation
  have h₁ : MeasurableSet {x : StartOneTriple | x.2.1 = tripleSecond ∧ x.2.2 < s} :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const)
  have h₂ : MeasurableSet {x : StartOneTriple | x.2.1 = tripleThird ∧ x.2.2 < s+t} :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const)
  exact ((measurable_of_finite (fun e : StartLetters => (Equiv.swap 0 1).trans e)).comp measurable_fst).ite
    h₁ (((measurable_of_finite (fun e : StartLetters => (Equiv.swap 1 2).trans e)).comp measurable_fst).ite
      h₂ measurable_fst)

theorem strict_read_orientation_left (s t : ℝ) (x : StartOneTriple) :
    strictReadOrientation s t x 0 = startOneTripleAStrict x s := by
  unfold strictReadOrientation startOneTripleAStrict
  dsimp only
  split_ifs with h₁ h₂ <;> simp [h₁,
    Equiv.swap_apply_of_ne_of_ne (show (0:Fin 3) ≠ 1 by decide) (show (0:Fin 3) ≠ 2 by decide)] <;> rfl

theorem strict_read_orientation_right (s t : ℝ) (x : StartOneTriple) :
    strictReadOrientation s t x 1 = startOneTripleBStrict s x t := by
  unfold strictReadOrientation startOneTripleBStrict
  dsimp only
  split_ifs <;> simp_all <;> rfl

private theorem orientation_eq_of_child_letters {f g : StartLetters}
    (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) : f = g := by
  apply Equiv.ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · obtain ⟨j, hj⟩ := g.surjective (f 2)
    have hj₀ : j ≠ 0 := fun h => (by decide : (0:Fin 3) ≠ 2)
      (f.injective (h₀.trans (h ▸ hj)))
    have hj₁ : j ≠ 1 := fun h => (by decide : (1:Fin 3) ≠ 2)
      (f.injective (h₁.trans (h ▸ hj)))
    have hj₂ : j = 2 := by omega
    rw [hj₂] at hj
    change f (⟨2, by decide⟩ : Fin 3) = g (⟨2, by decide⟩ : Fin 3)
    rw [show (⟨2, by decide⟩ : Fin 3) = 2 by decide]
    exact hj.symm

/-- Given the disjoint unordered triples, the entire strict chronological
orientation vector integrates against the associated finite product law. -/
theorem strict_chronological_product_test
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (κ L R s t : ℝ)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hκ : 0 ≤ κ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (F : (Fin n → StartLetters) → ℝ) :
    let μ := Measure.pi (fun i => startOneTripleMeasure (v i) κ L R)
    (∫ x, F (fun i => strictReadOrientation s t (x i)) ∂μ) =
      ∑ σ : Fin n → StartLetters, F σ *
        ∏ i, mergeOrientationMass κ s (s+t) (v i (σ i 0)) (v i (σ i 1)) (v i (σ i 2)) := by
  intro μ
  let V (x : Fin n → StartOneTriple) (i : Fin n) := strictReadOrientation s t (x i)
  have hV : Measurable V := .of_eval fun i => (strict_read_orientation_measurable s t).comp (measurable_pi_apply i)
  have hμ (i : Fin n) : IsProbabilityMeasure (startOneTripleMeasure (v i) κ L R) :=
    start_one_triple_probability (v i) κ L R (hs₁.trans hs₂) hκ (hu i)
  let _ : ∀ i : Fin n, IsProbabilityMeasure (startOneTripleMeasure (v i) κ L R) := hμ
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun i : Fin n => startOneTripleMeasure (v i) κ L R))
  have hi : Integrable F (μ.map V) :=
    Integrable.of_finite
  change (∫ x, F (V x) ∂μ) = _
  rw [← integral_map hV.aemeasurable (measurable_of_finite F).aestronglyMeasurable,
    integral_fintype hi]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hset : {x | V x = σ} =
      {x | ∀ i, startOneTripleAStrict (x i) s = σ i 0 ∧ startOneTripleBStrict s (x i) t = σ i 1} := by
    ext x
    constructor
    · intro h i
      change V x = σ at h
      have hi := congrFun h i
      exact ⟨(strict_read_orientation_left s t (x i)).symm.trans (congrArg (fun e : StartLetters => e 0) hi),
        (strict_read_orientation_right s t (x i)).symm.trans (congrArg (fun e : StartLetters => e 1) hi)⟩
    · intro h
      funext i
      exact orientation_eq_of_child_letters
        ((strict_read_orientation_left s t (x i)).trans (h i).1)
        ((strict_read_orientation_right s t (x i)).trans (h i).2)
  have hi (i : Fin n) :
      (∑ e : StartLetters, if e 0 = σ i 0 ∧ e 1 = σ i 1 then
        mergeOrientationMass κ s (s+t) (v i (e 0)) (v i (e 1)) (v i (e 2)) else 0) =
        mergeOrientationMass κ s (s+t) (v i (σ i 0)) (v i (σ i 1)) (v i (σ i 2)) := by
    rw [Finset.sum_eq_single_of_mem (σ i) (Finset.mem_univ _)]
    · simp
    · intro e _ he
      exact ite_eq_right fun h => he (orientation_eq_of_child_letters h.1 h.2)
  simp only [measureReal_def, Measure.map_apply hV (measurableSet_singleton σ), smul_eq_mul]
  change μ.real {x | V x = σ} * F σ = _
  rw [hset, strict_chronological_product_atoms n v κ L R s t hs₁ hs₂ hz₁ hz₂ hκ hu]
  simp only [hi, mul_comm]

/-- With a uniform reference ordering, the full chronological test
at a fixed split is exactly the shared triple-density expectation. -/
theorem strict_chronological_order_density {O Λ : Type*}
    [Fintype O] [Fintype Λ] [DecidableEq O] [DecidableEq Λ]
    (n : ℕ) (v : Λ → ℝ) (κ L R s t : ℝ)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R) (hκ : 0 ≤ κ)
    (F : (((Fin n × Fin 3) ⊕ O) ≃ Λ) → ℝ) :
    let P := (Fin n × Fin 3) ⊕ O
    let v' (e : P ≃ Λ) (i : Fin n) (j : Fin 3) := v (e (.inl (i,j)))
    (∀ e : P ≃ Λ, ∀ i : Fin n, ∀ σ : StartLetters,
      0 ≤ startUnmarkedMass (v' e i) κ L R (σ 0) (σ 1) (σ 2)) →
    (𝔼 e : P ≃ Λ, ∫ x, F ((markedTriplePermutation (fun i =>
      strictReadOrientation s t (x i))).trans e)
      ∂Measure.pi (fun i => startOneTripleMeasure (v' e i) κ L R)) =
      𝔼 e : P ≃ Λ,
        F e * ∏ i,
          (1-κ*(s*(v' e i 0-v' e i 2)+t*(v' e i 1-v' e i 2))) := by
  intro P v' hu
  have he (e : P ≃ Λ) :
      (∫ x, F ((markedTriplePermutation (fun i =>
        strictReadOrientation s t (x i))).trans e)
        ∂Measure.pi (fun i => startOneTripleMeasure (v' e i) κ L R)) =
      ∑ σ : Fin n → StartLetters, F ((markedTriplePermutation σ).trans e) *
        ∏ i, mergeOrientationMass κ s (s+t)
          (v' e i (σ i 0)) (v' e i (σ i 1)) (v' e i (σ i 2)) :=
    strict_chronological_product_test n (v' e) κ L R s t hs₁ hs₂ hz₁ hz₂ hκ (hu e)
      (fun σ => F ((markedTriplePermutation σ).trans e))
  simp_rw [he]
  exact triple_orientation_averaging n v κ s t F

end
end WindowMerge
