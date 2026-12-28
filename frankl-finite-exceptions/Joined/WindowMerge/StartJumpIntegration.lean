module

public import Joined.WindowMerge.ContinuousStartMeasure

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal Interval

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

/-- A jump observable is evaluated on the pre-mark order and the
absolute time. The unmarked part cannot contribute. -/
def startJumpObservable (F G : StartLetters → ℝ → ℝ) (x : StartOneTriple) : ℝ :=
  if x.2.1 = tripleSecond then F x.1 x.2.2
  else if x.2.1 = tripleThird then G x.1 x.2.2 else 0

theorem start_jump_observable_integral
    (v : Fin 3 → ℝ) (κ L R : ℝ) (F G : StartLetters → ℝ → ℝ)
    (hLR : L ≤ R) (hκ : 0 ≤ κ)
    (hu : ∀ e : StartLetters, 0 ≤ startUnmarkedMass v κ L R (e 0) (e 1) (e 2))
    (hFm : ∀ e, Measurable (F e)) (hGm : ∀ e, Measurable (G e))
    (hF : ∀ e, IntervalIntegrable (F e) volume L R) (hG : ∀ e, IntervalIntegrable (G e) volume L R) :
    (∫ x, startJumpObservable F G x ∂startOneTripleMeasure v κ L R) =
      ((∑ e : StartLetters,
        (κ*max (v (e 0)-v (e 1)) 0*(∫ u in L..R, F e u) +
          κ*max (v (e 1)-v (e 2)) 0*(∫ u in L..R, G e u)))/(Fintype.card StartLetters:ℝ)) := by
  let H := startJumpObservable F G
  have hprod (K : StartLetters → ℝ → ℝ) (hKm : ∀ e, Measurable (K e)) :
      Measurable (fun x : StartOneTriple => K x.1 x.2.2) := by
    have hEq (x : StartOneTriple) : K x.1 x.2.2 =
        ∑ e : StartLetters, if x.1 = e then K e x.2.2 else 0 := by
      rw [Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]
    simp_rw [hEq]
    exact Finset.measurable_sum _ fun e _ =>
      ((hKm e).comp (measurable_snd.comp measurable_snd)).ite
        (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
  have hm : Measurable H := by
    exact (hprod F hFm).ite
      (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
      ((hprod G hGm).ite
        (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const) measurable_const)
  let μ (e : StartLetters) (i : Fin 3) :=
    scaleContinuousMarks (startBranchWeight v κ L R e i) ((startBranchMeasure L R i).map (startBranchEmbedding e i))
  have hmap (e : StartLetters) (i : Fin 3) : Measurable (startBranchEmbedding e i) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have h0 (e : StartLetters) : (fun u => H (startBranchEmbedding e 0 u)) = fun _ => 0 := by
    funext u
    simp [H,startJumpObservable,startBranchEmbedding,tripleSecond,tripleThird]
  have h1 (e : StartLetters) : (fun u => H (startBranchEmbedding e 1 u)) = F e := by
    funext u
    simp [H,startJumpObservable,startBranchEmbedding,tripleSecond]
  have h2 (e : StartLetters) : (fun u => H (startBranchEmbedding e 2 u)) = G e := by
    funext u
    simp [H,startJumpObservable,startBranchEmbedding,tripleSecond,tripleThird]
  have hb₀ : startBranchMeasure L R 0 = Measure.dirac 0 := rfl
  have hb₁ : startBranchMeasure L R 1 = volume.restrict (Ioc L R) := by
    simp only [startBranchMeasure,show (1:Fin 3) ≠ tripleFirst by decide,ite_false]
  have hb₂ : startBranchMeasure L R 2 = volume.restrict (Ioc L R) := by
    simp only [startBranchMeasure,show (2:Fin 3) ≠ tripleFirst by decide,ite_false]
  have hi (e : StartLetters) (i : Fin 3) : Integrable H (μ e i) := by
    dsimp only [μ,scaleContinuousMarks]
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    apply (integrable_map_measure hm.aestronglyMeasurable (hmap e i).aemeasurable).2
    change Integrable (fun u => H (startBranchEmbedding e i u)) (startBranchMeasure L R i)
    fin_cases i
    · change Integrable (fun u => H (startBranchEmbedding e 0 u)) (startBranchMeasure L R 0)
      rw [h0]
      exact integrable_zero _ _ _
    · change Integrable (fun u => H (startBranchEmbedding e 1 u)) (startBranchMeasure L R 1)
      rw [h1,hb₁]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hLR).1 (hF e)
    · change Integrable (fun u => H (startBranchEmbedding e 2 u)) (startBranchMeasure L R 2)
      rw [h2,hb₂]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hLR).1 (hG e)
  have hw (e : StartLetters) (i : Fin 3) : 0 ≤ startBranchWeight v κ L R e i := by
    unfold startBranchWeight
    apply div_nonneg _ (Nat.cast_nonneg _)
    split
    · exact hu e
    · split <;> exact mul_nonneg hκ (le_max_right _ _)
  change (∫ x, H x ∂(∑ e, ∑ i, μ e i)) = _
  rw [integral_finsetSum_measure (fun e _ => integrable_finsetSum_measure.2 fun i _ => hi e i),Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_finsetSum_measure (fun i _ => hi e i),Fin.sum_univ_three]
  have ht (i : Fin 3) : (∫ x, H x ∂μ e i) = startBranchWeight v κ L R e i *
      (∫ u, H (startBranchEmbedding e i u) ∂startBranchMeasure L R i) := by
    dsimp only [μ,scaleContinuousMarks]
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hw e i),smul_eq_mul,
      integral_map (hmap e i).aemeasurable hm.aestronglyMeasurable]
  have hW₁ : startBranchWeight v κ L R e 1 =
      (κ*max (v (e 0)-v (e 1)) 0)/(Fintype.card StartLetters:ℝ) := rfl
  have hW₂ : startBranchWeight v κ L R e 2 =
      (κ*max (v (e 1)-v (e 2)) 0)/(Fintype.card StartLetters:ℝ) := rfl
  simp only [ht,h0,h1,h2,hb₁,hb₂,integral_zero,mul_zero,zero_add,← intervalIntegral.integral_of_le hLR,
    hW₁,hW₂]
  ring

end
end WindowMerge
