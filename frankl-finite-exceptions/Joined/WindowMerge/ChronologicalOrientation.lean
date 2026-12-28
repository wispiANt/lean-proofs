module

public import Joined.WindowMerge.MergeOrientation
public import Joined.WindowMerge.StrictStartPath

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

private theorem interval_two_constant_parts (L s R a b : ℝ) (hLs : L ≤ s) (hsR : s ≤ R) :
    (∫ u in L..R, if u ≤ s then a else b) = (s-L)*a+(R-s)*b := by
  let F (u : ℝ) := if u ≤ s then a else b
  have hleft : EqOn (fun _ : ℝ => a) F (Ioc L s) := fun u hu => (ite_eq_left hu.2).symm
  have hright : EqOn (fun _ : ℝ => b) F (Ioc s R) := fun u hu => (ite_eq_right (not_le_of_gt hu.1)).symm
  have hl : IntervalIntegrable F volume L s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hLs]
    exact (integrableOn_const (by simp [Real.volume_Ioc])).congr_fun hleft measurableSet_Ioc
  have hr : IntervalIntegrable F volume s R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsR]
    exact (integrableOn_const (by simp [Real.volume_Ioc])).congr_fun hright measurableSet_Ioc
  change (∫ u in L..R, F u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr]
  have hl' : (∫ u in L..s, F u) = ∫ _ in L..s, a := by
    rw [intervalIntegral.integral_of_le hLs, intervalIntegral.integral_of_le hLs]
    exact setIntegral_congr_fun measurableSet_Ioc hleft.symm
  have hr' : (∫ u in s..R, F u) = ∫ _ in s..R, b := by
    rw [intervalIntegral.integral_of_le hsR, intervalIntegral.integral_of_le hsR]
    exact setIntegral_congr_fun measurableSet_Ioc hright.symm
  rw [hl', hr']
  simp [intervalIntegral.integral_const, smul_eq_mul]

private theorem max_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with hx | hx
  · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]

/-- At a fixed split, the continuous pre-mark-order experiment has the
same joint child-letter distribution as the six-orientation density. -/
theorem chronological_orientation_pairing (v : Fin 3 → ℝ) (κ L R s t : ℝ)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hκ : 0 ≤ κ) (hu : ∀ e : StartLetters, 0 ≤ startUnmarkedMass v κ L R (e 0) (e 1) (e 2))
    (f g : Fin 3 → ℝ) :
    (∫ x, f (startOneTripleA x s)*g (startOneTripleB s x t)
      ∂startOneTripleMeasure v κ L R) =
      ∑ e : StartLetters,
        mergeOrientationMass κ s (s+t) (v (e 0)) (v (e 1)) (v (e 2))*f (e 0)*g (e 1) := by
  have hLR := hs₁.trans hs₂
  have hc := start_one_triple_cylinder_test v (fun _ : Unit => s) (fun _ : Unit => t)
    κ L R s hLR hκ hu (fun a => f (a ())) (fun b => g (b ()))
  rw [one_sided_observed_test] at hc
  simp only [id_eq, observeMark] at hc
  rw [hc]
  let A (e : StartLetters) := f (e 0)*g (e 1)
  let leftGap (e : StartLetters) := max (v (e 0)-v (e 1)) 0
  let leftReverse (e : StartLetters) := max (v (e 1)-v (e 0)) 0
  let rightGap (e : StartLetters) := max (v (e 1)-v (e 2)) 0
  let rightReverse (e : StartLetters) := max (v (e 2)-v (e 1)) 0
  let eL : StartLetters := Equiv.swap 0 1
  let eR : StartLetters := Equiv.swap 1 2
  have hA (e : StartLetters) (u : ℝ) :
      f (if u ≤ s then e 1 else e 0)*g (if u ≤ s then e 0 else e 1) =
        if u ≤ s then A (eL.trans e) else A e := by
    by_cases h : u ≤ s <;> simp [h, A, eL]
  have hB (e : StartLetters) (u : ℝ) :
      g (if u-s ≤ t then e 2 else e 1) = if u ≤ s+t then g (e 2) else g (e 1) := by
    by_cases hz : u ≤ s+t
    · have hu' : u-s ≤ t := by linarith
      simp [hz, hu']
    · have hu' : ¬ u-s ≤ t := by intro h; exact hz (by linarith)
      simp [hz, hu']
  simp_rw [hA, hB, interval_two_constant_parts L s R _ _ hs₁ hs₂,
    interval_two_constant_parts L (s+t) R _ _ hz₁ hz₂]
  have hEL : (∑ e : StartLetters, κ*leftGap e*((s-L)*A (eL.trans e))) =
      ∑ e : StartLetters, κ*leftReverse e*((s-L)*A e) := by
    refine Fintype.sum_equiv (Equiv.equivCongr eL (Equiv.refl (Fin 3))) _ _ ?_
    intro e
    change κ*leftGap e*((s-L)*A (eL.trans e)) =
      κ*leftReverse (eL.symm.trans e)*((s-L)*A (eL.symm.trans e))
    simp [eL, leftGap, leftReverse, Equiv.symm_swap]
  have hER : (∑ e : StartLetters, κ*rightGap e*((s+t-L)*A (eR.trans e))) =
      ∑ e : StartLetters, κ*rightReverse e*((s+t-L)*A e) := by
    refine Fintype.sum_equiv (Equiv.equivCongr eR (Equiv.refl (Fin 3))) _ _ ?_
    intro e
    change κ*rightGap e*((s+t-L)*A (eR.trans e)) =
      κ*rightReverse (eR.symm.trans e)*((s+t-L)*A (eR.symm.trans e))
    simp [eR, rightGap, rightReverse, Equiv.symm_swap]
  have he (e : StartLetters) :
      κ*rightGap e*f (e 0)*((s+t-L)*g (e 2)+(R-(s+t))*g (e 1)) =
        κ*rightGap e*((s+t-L)*A (eR.trans e))+κ*rightGap e*((R-(s+t))*A e) := by
    simp [A, eR, Equiv.swap_apply_of_ne_of_ne (show (0:Fin 3) ≠ 1 by decide)
      (show (0:Fin 3) ≠ 2 by decide)]
    ring
  change ((∑ e : StartLetters, (startUnmarkedMass v κ L R (e 0) (e 1) (e 2)*f (e 0)*g (e 1) +
    κ*leftGap e*((s-L)*A (eL.trans e)+(R-s)*A e) +
    κ*rightGap e*f (e 0)*((s+t-L)*g (e 2)+(R-(s+t))*g (e 1)))) / _) = _
  simp_rw [he, mul_add, Finset.sum_add_distrib]
  rw [hEL, hER]
  simp only [← Finset.sum_add_distrib, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial_succ]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [merge_orientation_mass]
  have hL : leftGap e-leftReverse e = v (e 0)-v (e 1) := by
    simpa only [leftGap, leftReverse, neg_sub] using max_sub_max_neg (v (e 0)-v (e 1))
  have hR : rightGap e-rightReverse e = v (e 1)-v (e 2) := by
    simpa only [rightGap, rightReverse, neg_sub] using max_sub_max_neg (v (e 1)-v (e 2))
  change ((1-κ*R*(leftGap e+rightGap e)-κ*(-L)*(leftReverse e+rightReverse e))*f (e 0)*g (e 1) +
      (κ*leftReverse e*((s-L)*A e)+κ*leftGap e*((R-s)*A e)) +
      (κ*rightReverse e*((s+t-L)*A e)+κ*rightGap e*((R-(s+t))*A e))) / 6 = _
  dsimp only [A]
  linear_combination (-κ / 6 * s * f (e 0)*g (e 1))*hL +
    (-κ / 6 * (s+t) * f (e 0)*g (e 1))*hR

/-- At deterministic reads the strict chronological convention has the
same oriented law, since a mark at either read time has zero mass. -/
theorem strict_chronological_orientation_pairing (v : Fin 3 → ℝ) (κ L R s t : ℝ)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hκ : 0 ≤ κ) (hu : ∀ e : StartLetters, 0 ≤ startUnmarkedMass v κ L R (e 0) (e 1) (e 2))
    (f g : Fin 3 → ℝ) :
    (∫ x, f (startOneTripleAStrict x s)*g (startOneTripleBStrict s x t)
      ∂startOneTripleMeasure v κ L R) =
      ∑ e : StartLetters,
        mergeOrientationMass κ s (s+t) (v (e 0)) (v (e 1)) (v (e 2))*f (e 0)*g (e 1) := by
  let μ := startOneTripleMeasure v κ L R
  have hab : ∀ᵐ x ∂μ, ¬(x.2.1 = 1 ∧ x.2.2 = s) := by
    rw [ae_iff]
    simpa only [not_not] using start_one_triple_mark_time_null v κ L R s 1 (by decide)
  have hbo : ∀ᵐ x ∂μ, ¬(x.2.1 = 2 ∧ x.2.2 = s+t) := by
    rw [ae_iff]
    simpa only [not_not] using start_one_triple_mark_time_null v κ L R (s+t) 2 (by decide)
  have he :
      (fun x => f (startOneTripleAStrict x s)*g (startOneTripleBStrict s x t)) =ᵐ[μ]
      fun x => f (startOneTripleA x s)*g (startOneTripleB s x t) := by
    filter_upwards [hab,hbo] with ⟨e,i,u⟩ h₁ h₂
    change ¬(i = 1 ∧ u = s) at h₁
    change ¬(i = 2 ∧ u = s+t) at h₂
    have hAB : (i = 1 ∧ u < s) ↔ i = 1 ∧ u ≤ s :=
      ⟨fun h => ⟨h.1,h.2.le⟩, fun h => ⟨h.1,lt_of_le_of_ne h.2 (fun h' => h₁ ⟨h.1,h'⟩)⟩⟩
    have hBO : (i = 2 ∧ u < s+t) ↔ i = 2 ∧ u ≤ s+t :=
      ⟨fun h => ⟨h.1,h.2.le⟩, fun h => ⟨h.1,lt_of_le_of_ne h.2 (fun h' => h₂ ⟨h.1,h'⟩)⟩⟩
    simp only [startOneTripleAStrict, startOneTripleA, startOneTripleBStrict, startOneTripleB,
      show tripleSecond = (1:Fin 3) by decide, show tripleThird = (2:Fin 3) by decide, hAB, hBO]
  rw [integral_congr_ae he]
  exact chronological_orientation_pairing v κ L R s t hs₁ hs₂ hz₁ hz₂ hκ hu f g

theorem strict_chronological_orientation_atom (v : Fin 3 → ℝ) (κ L R s t : ℝ)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hκ : 0 ≤ κ) (hu : ∀ e : StartLetters, 0 ≤ startUnmarkedMass v κ L R (e 0) (e 1) (e 2))
    (a b : Fin 3) :
    (startOneTripleMeasure v κ L R).real
      {x | startOneTripleAStrict x s = a ∧ startOneTripleBStrict s x t = b} =
      ∑ e : StartLetters, if e 0 = a ∧ e 1 = b then
        mergeOrientationMass κ s (s+t) (v (e 0)) (v (e 1)) (v (e 2)) else 0 := by
  let T := {x | startOneTripleAStrict x s = a ∧ startOneTripleBStrict s x t = b}
  have hT : MeasurableSet T :=
    (measurableSet_eq_fun (start_A_strict_measurable s) measurable_const).inter
      (measurableSet_eq_fun (start_B_strict_measurable s t) measurable_const)
  let f (x : Fin 3) : ℝ := if x = a then 1 else 0
  let g (y : Fin 3) : ℝ := if y = b then 1 else 0
  have hl (x : StartOneTriple) :
      f (startOneTripleAStrict x s)*g (startOneTripleBStrict s x t) =
        T.indicator (fun _ => 1) x := by
    by_cases h₁ : startOneTripleAStrict x s = a <;>
      by_cases h₂ : startOneTripleBStrict s x t = b <;> simp [T,f,g,h₁,h₂]
  have hr (e : StartLetters) :
      mergeOrientationMass κ s (s+t) (v (e 0)) (v (e 1)) (v (e 2))*f (e 0)*g (e 1) =
        if e 0 = a ∧ e 1 = b then mergeOrientationMass κ s (s+t) (v (e 0)) (v (e 1)) (v (e 2)) else 0 := by
    by_cases h₁ : e 0 = a <;> by_cases h₂ : e 1 = b <;> simp [f,g,h₁,h₂]
  have h := strict_chronological_orientation_pairing v κ L R s t hs₁ hs₂ hz₁ hz₂ hκ hu f g
  simp_rw [hl, hr] at h
  rwa [integral_indicator hT, setIntegral_const, smul_eq_mul, mul_one] at h

/-- At a fixed pair of child reads, the full product of strict marked paths
has exactly the product of the six-orientation atom masses. -/
theorem strict_chronological_product_atoms
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (κ L R s t : ℝ)
    (hs₁ : L ≤ s) (hs₂ : s ≤ R) (hz₁ : L ≤ s+t) (hz₂ : s+t ≤ R)
    (hκ : 0 ≤ κ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (a b : Fin n → Fin 3) :
    let μ i := startOneTripleMeasure (v i) κ L R
    (Measure.pi μ).real {x | ∀ i, startOneTripleAStrict (x i) s = a i ∧
      startOneTripleBStrict s (x i) t = b i} =
    ∏ i, ∑ e : StartLetters, if e 0 = a i ∧ e 1 = b i then
      mergeOrientationMass κ s (s+t) (v i (e 0)) (v i (e 1)) (v i (e 2)) else 0 := by
  intro μ
  let T (i : Fin n) := {x | startOneTripleAStrict x s = a i ∧ startOneTripleBStrict s x t = b i}
  have hset : {x | ∀ i, startOneTripleAStrict (x i) s = a i ∧ startOneTripleBStrict s (x i) t = b i} =
      Set.pi univ T := by simp [T, Set.pi]
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ =>
    strict_chronological_orientation_atom (v i) κ L R s t hs₁ hs₂ hz₁ hz₂ hκ (hu i) (a i) (b i)

end
end WindowMerge
