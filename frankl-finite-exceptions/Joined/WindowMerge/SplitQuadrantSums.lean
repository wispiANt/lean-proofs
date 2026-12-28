module

public import Mathlib.Analysis.MeanInequalities
public import Joined.WindowMerge.MeasuredSpreadPower
public import Joined.WindowMerge.SplitCovariancePower
public import Joined.WindowMerge.SplitJumpPowerQuadrant

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- Summing the covariance kernel across the four centered quadrants
charges only the separate weighted survival moments. -/
theorem split_covariance_four_quadrants (A B : Fin 2 → ℝ → ℝ)
    (D : Fin 2 → Fin 2 → ℝ × ℝ → ℝ) (p ρ : ℝ) (hp₂ : 2 ≤ p) (hp₃ : p ≤ 3) (hρ : 0 ≤ ρ)
    (hD : ∀ i j, Measurable (D i j)) (hA : ∀ i, Measurable (A i)) (hB : ∀ j, Measurable (B j))
    (hA₀ : ∀ i x, 0 ≤ A i x) (hB₀ : ∀ j x, 0 ≤ B j x)
    (hiA : ∀ i, IntegrableOn (fun x => x^(p-1)*A i x) (Ioi (0:ℝ)))
    (hiB : ∀ j, IntegrableOn (fun x => x^(p-1)*B j x) (Ioi (0:ℝ)))
    (hjoint : ∀ i j z, 0 < z.1 → 0 < z.2 →
      |D i j z| ≤ ρ*Real.sqrt (A i z.1)*Real.sqrt (B j z.2))
    (hmarg : ∀ i j z, 0 < z.1 → 0 < z.2 → |D i j z| ≤ 2*A i z.1 ∧ |D i j z| ≤ 2*B j z.2) :
    let m := volume.restrict (Ioi (0:ℝ))
    let a (i : Fin 2) := ∫ x, x^(p-1)*A i x ∂m
    let b (j : Fin 2) := ∫ x, x^(p-1)*B j x ∂m
    (∑ i, ∑ j, ∫ z, |z.1+z.2|^(p-2)*|D i j z| ∂m.prod m) ≤
      16*Real.sqrt (2*ρ)*((∑ i, a i)+(∑ j, b j)) := by
  intro m a b
  have hpos : ∀ᵐ x ∂m, 0 < x := ae_restrict_mem measurableSet_Ioi
  have ha (i : Fin 2) : 0 ≤ a i := integral_nonneg_of_ae (hpos.mono fun x hx =>
    mul_nonneg (Real.rpow_nonneg hx.le _) (hA₀ i x))
  have hb (i : Fin 2) : 0 ≤ b i := integral_nonneg_of_ae (hpos.mono fun x hx =>
    mul_nonneg (Real.rpow_nonneg hx.le _) (hB₀ i x))
  have hq (i j : Fin 2) :
      (∫ z, |z.1+z.2|^(p-2)*|D i j z| ∂m.prod m) ≤
        8*Real.sqrt (2*ρ)*(a i+b j) := by
    refine (split_covariance_power_quadrant (D i j) (A i) (B j) p ρ hp₂ hp₃ hρ (hD i j)
      (hA i) (hB j) (hA₀ i) (hB₀ j) (hiA i) (hiB j) (hjoint i j) (hmarg i j)).trans ?_
    have h₁ := Real.geom_mean_le_arith_mean2_weighted (w₁ := 3/4) (w₂ := 1/4)
      (by norm_num) (by norm_num) (ha i) (hb j) (by norm_num)
    have h₂ := Real.geom_mean_le_arith_mean2_weighted (w₁ := 3/4) (w₂ := 1/4)
      (by norm_num) (by norm_num) (hb j) (ha i) (by norm_num)
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (by positivity)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hq i j).trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Summing the mixed-jump kernel across the four finite centered quadrants
keeps the displacement-window cost linear. -/
theorem split_jump_four_quadrants (A B : Fin 2 → ℝ → ℝ) (D : Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (R h p k : ℝ) (hR : 0 < R) (hh : 2 ≤ h) (hh₃ : h ≤ 3) (hp : h < p) (hk : 0 ≤ k)
    (hD : ∀ i j, Measurable (D i j)) (hA : ∀ i, Measurable (A i)) (hB : ∀ j, Measurable (B j))
    (hA' : ∀ i x, A i x ∈ Icc (0:ℝ) 1) (hB' : ∀ j x, B j x ∈ Icc (0:ℝ) 1)
    (hD₁ : ∀ i j z, z ∈ Ioc (0:ℝ) R ×ˢ Ioc (0:ℝ) R →
      |D i j z| ≤ k*(A i z.1)^(1-1/p)*(B j z.2)^(1/p))
    (hD₂ : ∀ i j z, z ∈ Ioc (0:ℝ) R ×ˢ Ioc (0:ℝ) R →
      |D i j z| ≤ k*(A i z.1)^(1/p)*(B j z.2)^(1-1/p)) :
    let m := volume.restrict (Ioc (0:ℝ) R)
    let a (i : Fin 2) := ∫ x, x^(h-1)*A i x ∂m
    let b (j : Fin 2) := ∫ x, x^(h-1)*B j x ∂m
    let C := R/(h^(1/p)*(1-(h-1)/(p-1))^(1-1/p))
    (∑ i, ∑ j, ∫ z, (z.1+z.2)^(h-1)*|D i j z| ∂m.prod m) ≤
      8*k*C*((∑ i, a i)+(∑ j, b j)) := by
  intro m a b C
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    split_jump_power_quadrant (A i) (B j) (D i j) R h p k hR hh hh₃ hp hk
      (hA i) (hB j) (hD i j) (hA' i) (hB' j) (hD₁ i j) (hD₂ i j)).trans_eq ?_
  change (∑ i : Fin 2, ∑ j : Fin 2, 4*k*C*(a i+b j)) = _
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring


private theorem measured_ray_data {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (a R h : ℝ) (hR : 0 < R) (hh : 2 ≤ h)
    (hx : ∀ᵐ x ∂μ, X x ∈ Icc (a-R) (a+R)) :
    let U (i : Fin 2) (x : ℝ) := measuredCutoffTail μ X (if i = 0 then a+x else a-x)
    let A i x := U i x*(1-U i x)
    (∀ i, Measurable (A i)) ∧ (∀ i x, A i x ∈ Icc (0:ℝ) 1) ∧
    (∑ i, ∫ x in Ioc (0:ℝ) R, x^(h-1)*A i x) ≤ (∫ x, |X x-a|^h ∂μ)/h := by
  intro U A
  have ht : Measurable (measuredCutoffTail μ X) :=
    (show Antitone (measuredCutoffTail μ X) from
      fun _ _ h => measureReal_mono fun _ hz => h.trans hz).measurable
  refine ⟨fun i => ?_, fun i x => ?_, ?_⟩
  · have hu : Measurable (U i) := by
      unfold U
      split_ifs <;> exact ht.comp (by fun_prop)
    exact hu.mul (measurable_const.sub hu)
  · have hu : U i x ∈ Icc (0:ℝ) 1 := by
      refine ⟨measureReal_nonneg, ?_⟩
      exact (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])
    exact ⟨mul_nonneg hu.1 (sub_nonneg.mpr hu.2),
      (mul_le_of_le_one_right hu.1 (sub_le_self _ hu.1)).trans hu.2⟩
  · simpa [Fin.sum_univ_two, A, U, intervalIntegral.integral_of_le hR.le] using
      measured_spread_weighted_rays μ X hX a R h hR.le (by linarith) hx

/-- Apply the two asymmetric jump bounds directly to measured cutoff
laws, charging the two absolute moments only once across both rays. -/
theorem measured_jump_quadrants {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (Y : Ω' → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (D : Fin 2 → Fin 2 → ℝ × ℝ → ℝ) (a b R h p k : ℝ)
    (hR : 0 < R) (hh : 2 ≤ h) (hh₃ : h ≤ 3) (hp : h < p) (hk : 0 ≤ k)
    (hx : ∀ᵐ x ∂μ, X x ∈ Icc (a-R) (a+R))
    (hy : ∀ᵐ y ∂ν, Y y ∈ Icc (b-R) (b+R))
    (hD : ∀ i j, Measurable (D i j)) :
    let U (i : Fin 2) (x : ℝ) := measuredCutoffTail μ X (if i = 0 then a+x else a-x)
    let V (j : Fin 2) (y : ℝ) := measuredCutoffTail ν Y (if j = 0 then b+y else b-y)
    let A i x := U i x*(1-U i x)
    let B j y := V j y*(1-V j y)
    let m := volume.restrict (Ioc (0:ℝ) R)
    let C := R/(h^(1/p)*(1-(h-1)/(p-1))^(1-1/p))
    (∀ i j z, z ∈ Ioc (0:ℝ) R ×ˢ Ioc (0:ℝ) R →
      |D i j z| ≤ k*(A i z.1)^(1-1/p)*(B j z.2)^(1/p)) →
    (∀ i j z, z ∈ Ioc (0:ℝ) R ×ˢ Ioc (0:ℝ) R →
      |D i j z| ≤ k*(A i z.1)^(1/p)*(B j z.2)^(1-1/p)) →
    (∑ i, ∑ j, ∫ z, (z.1+z.2)^(h-1)*|D i j z| ∂m.prod m) ≤
      8*k*C*((∫ x, |X x-a|^h ∂μ)/h+(∫ y, |Y y-b|^h ∂ν)/h) := by
  intro U V A B m C h₁ h₂
  obtain ⟨ha, ha', hi⟩ := measured_ray_data μ X hX a R h hR hh hx
  obtain ⟨hb, hb', hj⟩ := measured_ray_data ν Y hY b R h hR hh hy
  have hpos : 0 < h := by linarith
  have hden : 0 ≤ 1-(h-1)/(p-1) :=
    sub_nonneg.mpr ((div_le_one (by linarith : 0 < p-1)).2 (by linarith))
  have hc : 0 ≤ C := by unfold C; positivity
  exact (split_jump_four_quadrants A B D R h p k hR hh hh₃ hp hk hD ha hb ha' hb' h₁ h₂).trans
    (mul_le_mul_of_nonneg_left (add_le_add hi hj) (by positivity : 0 ≤ 8*k*C))


private theorem extend_ray (R h : ℝ) (_hR : 0 < R) (hh : 2 ≤ h)
    (A : ℝ → ℝ) (ha : Measurable A) (ha' : ∀ x, A x ∈ Icc (0:ℝ) 1) :
    let m := volume.restrict (Ioi (0:ℝ))
    let F := (Ioc (0:ℝ) R).indicator A
    IntegrableOn (fun x => x^(h-1)*F x) (Ioi (0:ℝ)) ∧
    (∫ x, x^(h-1)*F x ∂m) = ∫ x in Ioc (0:ℝ) R, x^(h-1)*A x := by
  intro m F
  have hset : m.restrict (Ioc 0 R) = volume.restrict (Ioc 0 R) := by
    unfold m
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
  have heq : (fun x => x^(h-1)*F x) =
      (Ioc (0:ℝ) R).indicator (fun x => x^(h-1)*A x) := by
    funext x
    by_cases hx : x ∈ Ioc (0:ℝ) R <;> simp [F,hx]
  rw [heq, integral_indicator measurableSet_Ioc, hset]
  refine ⟨?_, rfl⟩
  change Integrable _ m
  rw [integrable_indicator_iff measurableSet_Ioc, IntegrableOn, hset]
  refine (integrable_const (R^(h-1))).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have ht := Real.rpow_nonneg hx.1.le (h-1)
  rw [Real.norm_of_nonneg (mul_nonneg ht (ha' x).1)]
  exact (mul_le_of_le_one_right ht (ha' x).2).trans
    (Real.rpow_le_rpow hx.1.le hx.2 (by linarith))

/-- Subtract the exceptional covariance error on the clipped square.
Only the residual enters the interpolation on the positive quadrant. -/
theorem measured_covariance_quadrants {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (Y : Ω' → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (D : Fin 2 → Fin 2 → ℝ × ℝ → ℝ) (a b R h ρ e : ℝ)
    (hR : 0 < R) (hh : 2 ≤ h) (hh₃ : h ≤ 3) (hρ : 0 ≤ ρ) (he : 0 ≤ e)
    (hx : ∀ᵐ x ∂μ, X x ∈ Icc (a-R) (a+R))
    (hy : ∀ᵐ y ∂ν, Y y ∈ Icc (b-R) (b+R))
    (hD : ∀ i j, Measurable (D i j)) :
    let U (i : Fin 2) (x : ℝ) := measuredCutoffTail μ X (if i = 0 then a+x else a-x)
    let V (j : Fin 2) (y : ℝ) := measuredCutoffTail ν Y (if j = 0 then b+y else b-y)
    let A i x := U i x*(1-U i x)
    let B j y := V j y*(1-V j y)
    let m := volume.restrict (Ioc (0:ℝ) R)
    (∀ i j z, z ∈ Ioc (0:ℝ) R ×ˢ Ioc (0:ℝ) R →
      |D i j z| ≤ ρ*Real.sqrt (A i z.1)*Real.sqrt (B j z.2)+e) →
    (∀ i j z, z ∈ Ioc (0:ℝ) R ×ˢ Ioc (0:ℝ) R →
      |D i j z| ≤ 2*A i z.1 ∧ |D i j z| ≤ 2*B j z.2) →
    (∑ i, ∑ j, ∫ z, |z.1+z.2|^(h-2)*|D i j z| ∂m.prod m) ≤
      16*Real.sqrt (2*ρ)*((∫ x, |X x-a|^h ∂μ)/h+(∫ y, |Y y-b|^h ∂ν)/h)
        +4*(2*R)^(h-2)*e*R^2 := by
  intro U V A B m hj hm
  obtain ⟨ha, ha', hi⟩ := measured_ray_data μ X hX a R h hR hh hx
  obtain ⟨hb, hb', hj'⟩ := measured_ray_data ν Y hY b R h hR hh hy
  let I := Ioc (0:ℝ) R
  let S := I ×ˢ I
  let n := volume.restrict (Ioi (0:ℝ))
  let F i := I.indicator (A i)
  let G j := I.indicator (B j)
  let E i j z := max (|D i j z|-e) 0
  let K i j := S.indicator (E i j)
  have hI : MeasurableSet I := measurableSet_Ioc
  have hS : MeasurableSet S := hI.prod hI
  have hE i j : Measurable (E i j) := by unfold E; fun_prop
  have hF i x : 0 ≤ F i x := indicator_nonneg (fun y _ => (ha' i y).1) x
  have hG j y : 0 ≤ G j y := indicator_nonneg (fun x _ => (hb' j x).1) y
  have hle i j z : |E i j z| ≤ |D i j z| := by
    unfold E
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ he) (abs_nonneg _)
  have hA i := extend_ray R h hR hh (A i) (ha i) (ha' i)
  have hB j := extend_ray R h hR hh (B j) (hb j) (hb' j)
  have hk := split_covariance_four_quadrants F G K h ρ hh hh₃ hρ
    (fun i j => (hE i j).indicator hS) (fun i => (ha i).indicator hI)
    (fun j => (hb j).indicator hI) hF hG (fun i => (hA i).1) (fun j => (hB j).1)
    (by
      intro i j z _ _
      by_cases hz : z ∈ S
      · rw [show K i j z = E i j z from indicator_of_mem hz _,
          show F i z.1 = A i z.1 from indicator_of_mem hz.1 _,
          show G j z.2 = B j z.2 from indicator_of_mem hz.2 _]
        unfold E
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_iff_le_add.mpr (hj i j z hz)) (by positivity)
      · rw [show K i j z = 0 from indicator_of_notMem hz _, abs_zero]
        positivity)
    (by
      intro i j z _ _
      by_cases hz : z ∈ S
      · rw [show K i j z = E i j z from indicator_of_mem hz _,
          show F i z.1 = A i z.1 from indicator_of_mem hz.1 _,
          show G j z.2 = B j z.2 from indicator_of_mem hz.2 _]
        exact ⟨(hle i j z).trans (hm i j z hz).1, (hle i j z).trans (hm i j z hz).2⟩
      · rw [show K i j z = 0 from indicator_of_notMem hz _, abs_zero]
        exact ⟨mul_nonneg (by norm_num) (hF _ _), mul_nonneg (by norm_num) (hG _ _)⟩)
  have hs : (n.prod n).restrict S = m.prod m := by
    have hr : n.restrict I = m := by
      unfold n I m
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
    rw [show S = I ×ˢ I from rfl, ← Measure.prod_restrict, hr]
  let w (z : ℝ × ℝ) := |z.1+z.2|^(h-2)
  let L := (2*R)^(h-2)
  have hw z : 0 ≤ w z := Real.rpow_nonneg (abs_nonneg _) _
  have hw' (z : ℝ × ℝ) (hz : z ∈ S) : w z ≤ L := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
    rw [abs_of_pos (add_pos hz.1.1 hz.2.1)]
    linarith [hz.1.2,hz.2.2]
  have hae : ∀ᵐ z ∂m.prod m, z ∈ S := by
    rw [← hs]
    exact ae_restrict_mem hS
  have hmass : (m.prod m).real univ = R^2 := by
    rw [measureReal_def, ← univ_prod_univ, Measure.prod_prod]
    simp [m, Real.volume_Ioc,
      ENNReal.toReal_ofReal hR.le, pow_two]
  have hq i j : (∫ z, w z*|D i j z| ∂m.prod m) ≤
      (∫ z, w z*|K i j z| ∂n.prod n)+L*e*R^2 := by
    have heq : (fun z => w z*|K i j z|) = S.indicator (fun z => w z*|E i j z|) := by
      funext z
      by_cases hz : z ∈ S <;> simp [K,hz]
    rw [heq, integral_indicator hS, hs]
    have hint : Integrable (fun z => w z*|E i j z|) (m.prod m) := by
      have hme : Measurable w := by unfold w; fun_prop
      refine (integrable_const (L*2)).mono' (by fun_prop) ?_
      filter_upwards [hae] with z hz
      rw [Real.norm_of_nonneg (mul_nonneg (hw _) (abs_nonneg _))]
      exact mul_le_mul (hw' z hz) ((hle i j z).trans ((hm i j z hz).1.trans
        (mul_le_of_le_one_right (by norm_num) (ha' i z.1).2))) (abs_nonneg _) ((hw z).trans (hw' z hz))
    have hc : (∫ _ : ℝ × ℝ, L*e ∂m.prod m) = L*e*R^2 := by
      rw [integral_const, hmass, smul_eq_mul, mul_comm]
    rw [← hc, ← integral_add hint (integrable_const _)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
      mul_nonneg (hw z) (abs_nonneg _)) (hint.add (integrable_const _)) ?_
    filter_upwards [hae] with z hz
    have hl : |D i j z| ≤ |E i j z|+e := by
      unfold E
      rw [abs_of_nonneg (le_max_right (|D i j z|-e) 0)]
      exact sub_le_iff_le_add.mp (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left hl (hw z)).trans (by
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hw' z hz) he))
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hq i j).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  refine add_le_add (hk.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))) ?_
  · exact (Finset.sum_congr rfl fun i _ => (hA i).2).le.trans hi
  · exact (Finset.sum_congr rfl fun j _ => (hB j).2).le.trans hj'
  · unfold L
    exact le_of_eq (by ring)

end
end WindowMerge
