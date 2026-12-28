module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Joined.WindowMerge.MeasuredCutoffMoment
public import Joined.WindowMerge.TranslatedStepMass

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace WindowMerge

noncomputable section

private theorem spread_majorant (h M : ℝ) (hh : 2 < h) (_hM : 0 ≤ M) :
    ∃ g : ℝ → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧
      ∀ x t : ℝ, 0 ≤ t → t ≤ 1 → |x|^h*t^2 ≤ M → t ≤ g x := by
  let q := h/2
  let f := (Ioi (1:ℝ)).indicator (fun x : ℝ => Real.sqrt M*x^(-q))
  let b := (Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ))
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioi).2
    ((integrableOn_Ioi_rpow_of_lt (by unfold q; linarith : -q < -1) zero_lt_one).const_mul _)
  have hb : Integrable b := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (by simp) (by simp))
  have hn x : 0 ≤ f x := by
    by_cases hx : x ∈ Ioi (1:ℝ)
    · rw [show f x = _ from indicator_of_mem hx _]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hx.le) _)
    · simp [f,hx]
  have hc x : 0 ≤ b x := indicator_nonneg (fun _ _ => zero_le_one) _
  have ht x (hx : 1 < x) (t : ℝ) (ht : x^h*t^2 ≤ M) : t ≤ f x := by
    have hx₀ := zero_lt_one.trans hx
    have he : (x^q)^2 = x^h := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le]
      congr 1
      unfold q
      push_cast
      ring
    rw [← he, ← mul_pow] at ht
    rw [show f x = _ from indicator_of_mem (show x ∈ Ioi (1:ℝ) from hx) _,
      Real.rpow_neg hx₀.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx₀ _), mul_comm]
    exact Real.le_sqrt_of_sq_le ht
  have hneg : Integrable (fun x : ℝ => f (-x)) volume := by
    simpa only [Function.comp_def] using (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hf
  refine ⟨fun x => b x+f x+f (-x), (hb.add hf).add hneg, fun x =>
    add_nonneg (add_nonneg (hc x) (hn x)) (hn _), ?_⟩
  · intro x t _ ht₁ ht₂
    rcases lt_or_ge x (-1) with hx|hx
    · rw [abs_of_neg (by linarith : x < 0)] at ht₂
      exact (ht _ (by linarith : 1 < -x) t ht₂).trans (le_add_of_nonneg_left (add_nonneg (hc _) (hn _)))
    rcases le_or_gt x 1 with hx'|hx'
    · have hbx : b x = 1 := indicator_of_mem (show x ∈ Icc (-1:ℝ) 1 from ⟨hx,hx'⟩) _
      linarith only [ht₁,hbx,hn x,hn (-x)]
    · rw [abs_of_pos (zero_lt_one.trans hx')] at ht₂
      exact (ht x hx' t ht₂).trans ((le_add_of_nonneg_left (hc _)).trans (le_add_of_nonneg_right (hn _)))

private theorem bound_cutoff_spread {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X) (h M : ℝ) (hh : 2 < h)
    (hx : Integrable (fun x => |X x|^h) μ ∧ (∫ x, |X x|^h ∂μ) ≤ M)
    (g : ℝ → ℝ) (hg : ∀ x t : ℝ, 0 ≤ t → t ≤ 1 → |x|^h*t^2 ≤ M → t ≤ g x) (x : ℝ) :
    measuredCutoffSpread μ X x ≤ g x := by
  have ht : measuredCutoffTail μ X x ∈ Icc (0:ℝ) 1 :=
    ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])⟩
  refine hg x _ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr
    ((mul_le_of_le_one_right ht.1 (sub_le_self _ ht.1)).trans ht.2)) ?_
  unfold measuredCutoffSpread
  rw [Real.sq_sqrt (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
  have hq := measured_cutoff_tail_moment μ X hX 0 x h (by linarith) (by simpa using hx.1)
  simp only [sub_zero] at hq
  exact hq.trans hx.2

/-- Uniform removal of the exterior of the displacement square in §15.2.
The mixed kernel may be extended by zero outside its own clip. -/
theorem measured_merge_uniform_tail {Ω Ω' : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
    (μ : ∀ n, Measure (Ω n)) (ν : ∀ n, Measure (Ω' n))
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (X : ∀ n, Ω n → ℝ) (Y : ∀ n, Ω' n → ℝ)
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (h M C : ℝ) (hh : 2 < h) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 ≤ τ n)
    (hx : ∀ n, Integrable (fun x => |X n x|^h) (μ n) ∧ (∫ x, |X n x|^h ∂μ n) ≤ M)
    (hy : ∀ n, Integrable (fun y => |Y n y|^h) (ν n) ∧ (∫ y, |Y n y|^h ∂ν n) ≤ M)
    (D : ℕ → ℝ × ℝ → ℝ) (hD : ∀ n, Measurable (D n))
    (hb : ∀ n z, |D n z| ≤ C*τ n*measuredCutoffSpread (μ n) (X n) z.1*
      measuredCutoffSpread (ν n) (Y n) z.2) :
    ∀ ε > 0, ∀ᶠ R : ℝ in atTop, ∀ n,
      |(∫ z, D n z ∂(volume.prod volume)) -
        (∫ z in Ioc (-R) R ×ˢ Ioc (-R) R, D n z ∂(volume.prod volume))| ≤ ε*τ n := by
  obtain ⟨g,hg,hg₀,hg'⟩ := spread_majorant h M hh hM
  let m : Measure (ℝ × ℝ) := volume.prod volume
  let G (z : ℝ × ℝ) := C*(g z.1*g z.2)
  have hi : Integrable G m := (hg.mul_prod hg).const_mul C
  let S (R : ℝ) := Ioc (-R) R ×ˢ Ioc (-R) R
  have hs R : MeasurableSet (S R) := measurableSet_Ioc.prod measurableSet_Ioc
  have hm : Antitone (fun R => (S R)ᶜ) := by
    intro a b hab
    exact compl_subset_compl.mpr (Set.prod_mono (Ioc_subset_Ioc (neg_le_neg hab) hab)
      (Ioc_subset_Ioc (neg_le_neg hab) hab))
  have hz : (⋂ R, (S R)ᶜ) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    apply (mem_iInter.mp hz (|z.1|+|z.2|+1))
    have ha := abs_le.mp (le_refl |z.1|)
    have hb' := abs_le.mp (le_refl |z.2|)
    exact ⟨⟨by linarith [abs_nonneg z.2],by linarith [abs_nonneg z.2]⟩,
      ⟨by linarith [abs_nonneg z.1],by linarith [abs_nonneg z.1]⟩⟩
  have hlim := tendsto_setIntegral_of_antitone (fun R => (hs R).compl) hm ⟨0,hi.integrableOn⟩
  rw [hz,setIntegral_empty] at hlim
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with R hR
  intro n
  have hd z : ‖D n z‖ ≤ G z*τ n := by
    rw [Real.norm_eq_abs]
    have ha := bound_cutoff_spread (μ n) (X n) (hX n) h M hh (hx n) g hg' z.1
    have hb' := bound_cutoff_spread (ν n) (Y n) (hY n) h M hh (hy n) g hg' z.2
    refine (hb n z).trans ?_
    have ht := mul_nonneg hC (hτ n)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ha ht) hb' (Real.sqrt_nonneg _)
      (mul_nonneg ht (hg₀ _))).trans_eq (by unfold G; ring)
  have hdi : Integrable (D n) m :=
    (hi.mul_const (τ n)).mono' (hD n).aestronglyMeasurable (Eventually.of_forall hd)
  change |(∫ z, D n z ∂m) - (∫ z in S R, D n z ∂m)| ≤ _
  rw [← integral_add_compl (hs R) hdi, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.integrableOn.mul_const (τ n)) (Eventually.of_forall hd)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (le_of_lt hR) (hτ n)


/-- The smoothing functions can depend on both the radius and the
desired accuracy. The tail bound is independent of these choices. -/
theorem measured_gain_from_compact_steps {Ω Ω' : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]
    (μ : ∀ n, Measure (Ω n)) (ν : ∀ n, Measure (Ω' n))
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (X : ∀ n, Ω n → ℝ) (Y : ∀ n, Ω' n → ℝ)
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (h M C : ℝ) (hh : 2 < h) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n)
    (hx : ∀ n, Integrable (fun x => |X n x|^h) (μ n) ∧ (∫ x, |X n x|^h ∂μ n) ≤ M)
    (hy : ∀ n, Integrable (fun y => |Y n y|^h) (ν n) ∧ (∫ y, |Y n y|^h ∂ν n) ≤ M)
    (D : ℕ → ℝ × ℝ → ℝ) (hD : ∀ n, Measurable (D n))
    (hb : ∀ n z, |D n z| ≤ C*τ n*measuredCutoffSpread (μ n) (X n) z.1*
      measuredCutoffSpread (ν n) (Y n) z.2)
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (L : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hL : ∀ n, |L n| ≤ K*τ n)
    (hbox : ∀ R : ℝ, 0 < R → ∀ δ > 0, ∃ f g : ℝ → ℝ,
      Measurable f ∧ Integrable f volume ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, 1 < |x| → f x = 0) ∧
      (∫ x, f x) = 1 ∧
      Measurable g ∧ Integrable g volume ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, 1 < |x| → g x = 0) ∧
      (∫ x, g x) = 1 ∧
      ∀ᶠ n in atTop,
        |(∫ z in Ioc (-R) R ×ˢ Ioc (-R) R, D n z ∂(volume.prod volume))-
          L n*((∫ s in Ioc (-R) R, ∫ x, f (x-s) ∂P)*(∫ t in Ioc (-R) R, ∫ y, g (y-t) ∂Q))|
          ≤ δ*τ n) :
    Tendsto (fun n => ((∫ z, D n z ∂(volume.prod volume))-L n)/τ n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε/(4*(1+K))
  have hδ : 0 < δ := by unfold δ; positivity
  have ht := measured_merge_uniform_tail μ ν X Y hX hY h M C hh hM hC τ (fun n => (hτ n).le)
    hx hy D hD hb δ hδ
  obtain ⟨R,hr,ht',hp,hq⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.and
    ((translated_step_box_uniform P δ hδ).and (translated_step_box_uniform Q δ hδ)))).exists
  obtain ⟨f,g,hf,hi,hn,hs,hm,hg,hj,ho,htg,hmg,happrox⟩ := hbox R hr δ hδ
  let A := ∫ s in Ioc (-R) R, ∫ x, f (x-s) ∂P
  let B := ∫ t in Ioc (-R) R, ∫ y, g (y-t) ∂Q
  have ha : |A-1| ≤ δ := hp f hf hi hn hs hm
  have hbb : |B-1| ≤ δ := hq g hg hj ho htg hmg
  have hb' : |B| ≤ 1 := by
    obtain ⟨hl,hu⟩ := translated_step_mass_sandwich Q g hg hj ho htg hmg R
    exact (abs_of_nonneg (measureReal_nonneg.trans hl)).le.trans hu
  have hab : |A*B-1| ≤ 2*δ := by
    rw [show A*B-1=(A-1)*B+(B-1) by ring,two_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ hbb)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb').trans ha
  filter_upwards [happrox] with n hn'
  let T := ∫ z, D n z ∂(volume.prod volume)
  let U := ∫ z in Ioc (-R) R ×ˢ Ioc (-R) R, D n z ∂(volume.prod volume)
  have ht₁ : |T-U| ≤ δ*τ n := ht' n
  have ht₂ : |U-L n*(A*B)| ≤ δ*τ n := hn'
  have ht₃ : |L n*(A*B-1)| ≤ K*τ n*(2*δ) := by
    rw [abs_mul]
    exact mul_le_mul (hL n) hab (abs_nonneg _) (mul_nonneg hK (hτ n).le)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (hτ n),div_lt_iff₀ (hτ n)]
  change |T-L n| < _
  have hd : δ*(4*(1+K)) = ε := div_mul_cancel₀ _ (by positivity)
  rw [abs_lt]
  have hpos := mul_pos hε (hτ n)
  constructor <;> nlinarith only [(abs_le.mp ht₁).1,(abs_le.mp ht₁).2,
    (abs_le.mp ht₂).1,(abs_le.mp ht₂).2,(abs_le.mp ht₃).1,(abs_le.mp ht₃).2,
    congrArg (· * τ n) hd,hpos]

end
end WindowMerge
