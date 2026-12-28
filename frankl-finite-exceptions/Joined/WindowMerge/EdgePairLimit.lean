module

public import Joined.WindowMerge.GaussianReadLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology ENNReal
namespace WindowMerge
private theorem pair_error {x y : ℝ × ℝ} {d : ℝ} (hd : 0 ≤ d) (h : d ≤ dist x y) :
    d^2/2 ≤ (x.1-y.1)^2+(x.1+x.2-(y.1+y.2))^2 := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,le_max_iff] at h
  rcases h with h|h
  · have hh := pow_le_pow_left₀ hd h 2
    rw [sq_abs] at hh
    nlinarith [sq_nonneg (x.1+x.2-(y.1+y.2))]
  · have hh := pow_le_pow_left₀ hd h 2
    rw [sq_abs] at hh
    nlinarith [sq_nonneg (2*(x.1-y.1)+(x.2-y.2))]
open scoped NNReal in
open Filter Topology ProbabilityTheory in
theorem translated_edge_pair_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (X Y : ∀ n, Ω n → ℝ × ℝ)
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) (a b : ℝ≥0) (s t c : ℝ)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝 0))
    (hl : Tendsto (fun n => (μ n).map (Y n)) atTop
      (𝓝 (⟨(gaussianReal 0 a).prod (gaussianReal 0 b),inferInstance⟩ :
        ProbabilityMeasure (ℝ × ℝ))))
    (he : ∀ᶠ n in atTop,
      let A := fun x => (X n x).1-(Y n x).1+s
      let B := fun x => (X n x).1+(X n x).2-((Y n x).1+(Y n x).2)+(s+t)
      Integrable (fun x => (A x)^2) (μ n : Measure (Ω n)) ∧
      Integrable (fun x => (B x)^2) (μ n : Measure (Ω n)) ∧
      (∫ x, (A x)^2 ∂(μ n : Measure (Ω n))) ≤ 48*τ n*|s|+(582/c)*(τ n)^2*s^2 ∧
      (∫ x, (B x)^2 ∂(μ n : Measure (Ω n))) ≤ 48*τ n*|s+t|+(582/c)*(τ n)^2*(s+t)^2) :
    Tendsto (fun n => (μ n).map (X n)) atTop
      (𝓝 (⟨(gaussianReal (-s) a).prod (gaussianReal (-t) b),inferInstance⟩ :
        ProbabilityMeasure (ℝ × ℝ))) := by
  let F := Prod.map (fun x : ℝ => x-s) (fun y : ℝ => y-t)
  have hF : Continuous F := by unfold F; fun_prop
  refine weak_limit_of_coupled_displacements μ X (fun n => F ∘ Y n) hX
    (fun n => hF.measurable.comp (hY n)) _ ?_ ?_
  · intro δ hδ
    by_cases ht : δ = ⊤
    · simp [ht,edist_ne_top]
    let r := δ.toReal^2/2
    have hr : 0 < r := by have := ENNReal.toReal_pos hδ.ne' ht; unfold r; positivity
    let U (z u : ℝ) := 48*u*|z|+(582/c)*u^2*z^2
    have hu : Tendsto (fun n => ENNReal.ofReal ((U s (τ n)+U (s+t) (τ n))/r)) atTop (𝓝 0) := by
      have hc : Continuous (fun u => ENNReal.ofReal ((U s u+U (s+t) u)/r)) := by
        unfold U
        apply ENNReal.continuous_ofReal.comp
        fun_prop
      simpa [Function.comp_def,U] using (hc.tendsto 0).comp hτ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [he] with n hn
    obtain ⟨hi,hj,ha,hb⟩ := hn
    let A := fun x => (X n x).1-(Y n x).1+s
    let B := fun x => (X n x).1+(X n x).2-((Y n x).1+(Y n x).2)+(s+t)
    have H := mul_meas_ge_le_integral_of_nonneg
      (f := fun x => (A x)^2+(B x)^2) (ae_of_all _ fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (hi.add hj) r
    rw [integral_add hi hj] at H
    refine le_trans (measure_mono ?_) ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ {x | r ≤ (A x)^2+(B x)^2})
      (div_nonneg ((integral_nonneg (μ := (μ n : Measure (Ω n))) (fun x => add_nonneg (sq_nonneg (A x)) (sq_nonneg (B x)))).trans
        ?_) hr.le)).mpr ?_)
    · intro x hx
      have h := pair_error ENNReal.toReal_nonneg
        (show δ.toReal ≤ dist (X n x) (F (Y n x)) by
          rw [← ENNReal.toReal_ofReal (dist_nonneg (x := X n x) (y := F (Y n x))),← edist_dist]
          exact ENNReal.toReal_mono (edist_ne_top _ _) hx)
      change r ≤ (A x)^2+(B x)^2
      convert h using 1
      simp [F,A,B]
      ring
    · rw [integral_add hi hj]
      exact add_le_add ha hb
    · rw [le_div_iff₀ hr,mul_comm]
      exact H.trans (add_le_add ha hb)
  · have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl hF
    convert h using 1
    · funext n
      apply Subtype.ext
      exact (Measure.map_map hF.measurable (hY n)).symm
    · congr 1
      apply Subtype.ext
      change _ = Measure.map F ((gaussianReal 0 a).prod (gaussianReal 0 b))
      unfold F
      rw [← Measure.map_prod_map _ _ (show Measurable (fun x : ℝ => x-s) from measurable_id.sub_const s) (show Measurable (fun x : ℝ => x-t) from measurable_id.sub_const t),
        gaussianReal_map_sub_const,gaussianReal_map_sub_const,zero_sub,zero_sub]
end WindowMerge
