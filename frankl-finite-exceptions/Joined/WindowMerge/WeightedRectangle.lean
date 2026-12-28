module

public import Joined.WindowMerge.ClipDerivative

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section

def mergeRectangle (a b c d : ℝ) (g : ℝ → ℝ) (F : ℝ → ℝ → ℝ) :=
  ∫ t in c..d, ∫ s in a..b, g (s+t)*F t s

def rectBound (a b c d : ℝ) (F : ℝ → ℝ → ℝ) :=
  ClipBound (Icc c d ×ˢ Icc a b) (fun p => F p.1 p.2)

variable {a b c d : ℝ} {F G : ℝ → ℝ → ℝ}

theorem rectBound.sub (hf : rectBound a b c d F) (hg : rectBound a b c d G) :
    rectBound a b c d (fun t s => F t s-G t s) := ClipBound.sub hf hg

theorem rectBound.mul (hf : rectBound a b c d F) (hg : rectBound a b c d G) :
    rectBound a b c d (fun t s => F t s*G t s) := ClipBound.mul hf hg

theorem rectBound.sum {I : Type*} [Fintype I] (f : I → ℝ → ℝ → ℝ) (w : I → ℝ)
    (hf : ∀ i, rectBound a b c d (f i)) : rectBound a b c d (fun t s => ∑ i, w i*f i t s) := by
  choose C hC hc using fun i => (hf i).2
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul (hf i).1),
    ∑ i, |w i| *C i,Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hC i),?_⟩
  intro p hp
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hc i p hp) (abs_nonneg _)

theorem rectBound.slice (hf : rectBound a b c d F) (hab : a ≤ b) (g : ℝ → ℝ)
    (hi : ∀ a b, IntervalIntegrable g volume a b) {t : ℝ} (ht : t ∈ Icc c d) :
    IntervalIntegrable (fun s => g (s+t)*F t s) volume a b := by
  have h : IntervalIntegrable (fun s => g (s+t)) volume a b := by
    simpa using (hi (a+t) (b+t)).comp_add_right t
  obtain ⟨hm,C,hC,hf⟩ := hf
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hF : Measurable (F t) := hm.comp (measurable_const.prodMk measurable_id)
  refine Integrable.mono' (h.1.norm.mul_const C) (h.1.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [norm_mul,Real.norm_eq_abs (F t s)]
  exact mul_le_mul_of_nonneg_left (hf (t,s) ⟨ht,Ioc_subset_Icc_self hs⟩) (norm_nonneg _)

theorem mergeRectangle_sub (hab : a ≤ b) (hcd : c ≤ d) (g : ℝ → ℝ)
    (hg : Measurable g) (hi : ∀ x y, IntervalIntegrable g volume x y)
    (hf : rectBound a b c d F) (hk : rectBound a b c d G) :
    mergeRectangle a b c d g (fun t s => F t s-G t s) =
      mergeRectangle a b c d g F-mergeRectangle a b c d g G := by
  unfold mergeRectangle
  rw [← intervalIntegral.integral_sub
    (integrable_translated_clip _ _ _ _ hab hcd _ hg hi F hf)
    (integrable_translated_clip _ _ _ _ hab hcd _ hg hi G hk)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hcd]
  intro t ht
  simp only [mul_sub]
  exact intervalIntegral.integral_sub (hf.slice hab g hi ht) (hk.slice hab g hi ht)

theorem mergeRectangle_sum {I : Type*} [Fintype I] (hab : a ≤ b) (hcd : c ≤ d)
    (g : ℝ → ℝ) (hg : Measurable g) (hi : ∀ x y, IntervalIntegrable g volume x y)
    (f : I → ℝ → ℝ → ℝ) (w : I → ℝ) (hf : ∀ i, rectBound a b c d (f i)) :
    mergeRectangle a b c d g (fun t s => ∑ i, w i*f i t s) =
      ∑ i, w i*mergeRectangle a b c d g (f i) := by
  unfold mergeRectangle
  have he (i : I) := (integrable_translated_clip _ _ _ _ hab hcd _ hg hi (f i) (hf i)).const_mul (w i)
  simp_rw [← intervalIntegral.integral_const_mul (a := c) (b := d)]
  rw [← intervalIntegral.integral_finsetSum (fun i _ => he i)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hcd]
  intro t ht
  simp only [Finset.mul_sum,mul_left_comm (g _) (w _)]
  rw [intervalIntegral.integral_finsetSum (fun i _ => ((hf i).slice hab g hi ht).const_mul (w i))]
  exact Finset.sum_congr rfl fun _ _ => intervalIntegral.integral_const_mul _ _
end
end WindowMerge
