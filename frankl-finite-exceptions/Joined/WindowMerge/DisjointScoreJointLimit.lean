module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.UniformOn
public import Joined.WindowMerge.MergeGaussianInputs
public import Joined.WindowMerge.ProjectionCDFLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped BigOperators Topology InnerProductSpace NNReal

namespace WindowMerge

noncomputable section

theorem disjoint_rows_nonempty {n d q : ℕ} (h : q*d ≤ n) :
    (Window.disjointRows n d q).Nonempty :=
  ⟨WindowCompare.positionRows h,WindowCompare.position_rows_mem h⟩

def disjointRowLaw {n d q : ℕ} (h : q*d ≤ n) : ProbabilityMeasure (Fin q → Window.Row n) := by
  classical
  let S := Window.disjointRows n d q
  have hs : S.Nonempty := disjoint_rows_nonempty h
  exact ⟨uniformOn (S : Set (Fin q → Window.Row n)),
    isProbabilityMeasure_uniformOn S.finite_toSet (by simpa using hs)⟩

theorem rowLaw_real_event {n d q : ℕ} (h : q*d ≤ n)
    (P : (Fin q → Window.Row n) → Prop) [DecidablePred P] :
    (disjointRowLaw h : Measure (Fin q → Window.Row n)).real {X | P X} =
      Window.density (Window.disjointRows n d q) P := by
  classical
  let S := Window.disjointRows n d q
  let T := Finset.univ.filter P
  have he : (T : Set (Fin q → Window.Row n)) = {X | P X} := by ext X; simp [T]
  rw [← he]
  change (uniformOn (S : Set _) : Measure (Fin q → Window.Row n)).real (T : Set _) = _
  rw [measureReal_def,uniformOn_apply_finset,ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast,Window.density]
  have hSet : S ∩ T = (Window.disjointRows n d q).filter P := by
    ext z
    simp [S,T]
  rw [hSet]


def disjointScoreLaw {n d q : ℕ} (h : q*d ≤ n) (v : Fin n → ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin q)) :=
  (disjointRowLaw h).map (fun X => WithLp.toLp _ (fun i => Window.score v (X i)))

private theorem disjointScoreLaw_projection {n d q : ℕ} (h : q*d ≤ n)
    (v : Fin n → ℝ) (t : EuclideanSpace ℝ (Fin q)) (x : ℝ) :
    ((disjointScoreLaw h v : Measure (EuclideanSpace ℝ (Fin q))).map (fun y => inner ℝ y t)).real (Iic x) =
      Window.density (Window.disjointRows n d q) (fun X => (∑ i, t i*Window.score v (X i)) ≤ x) := by
  classical
  let F (X : Fin q → Window.Row n) := WithLp.toLp 2 (fun i => Window.score v (X i))
  have hF : Measurable F := measurable_of_finite _
  have ht : Measurable (fun y => inner ℝ y t) := (continuous_id.inner continuous_const).measurable
  simp only [disjointScoreLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map ht hF,measureReal_def,Measure.map_apply (ht.comp hF) measurableSet_Iic]
  have he : (fun X => inner ℝ (F X) t) ⁻¹' Iic x =
      {X | (∑ i, t i*Window.score v (X i)) ≤ x} := by
    ext X
    simp only [Set.mem_preimage,Set.mem_Iic,F,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
      Pi.star_apply,RCLike.star_def,RCLike.conj_to_real,WithLp.ofLp_toLp]
    rfl
  change (disjointRowLaw h : Measure (Fin q → Window.Row n)).real ((fun X => inner ℝ (F X) t) ⁻¹' Iic x) = _
  rw [he]
  exact rowLaw_real_event h _

private theorem gaussian_projection_map {q : ℕ} (t : EuclideanSpace ℝ (Fin q)) :
    (stdGaussian (EuclideanSpace ℝ (Fin q))).map (fun y => inner ℝ y t) =
      gaussianReal 0 ((‖t‖^2).toNNReal) := by
  let L := innerSL ℝ t
  have he : (fun y => inner ℝ y t) = L := by
    funext y
    exact real_inner_comm t y
  rw [he,IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian]
  simp [L]

private theorem gaussian_scaled_cdf (σ : ℝ) (hσ : 0 < σ) (x : ℝ) :
    (gaussianReal 0 ((σ^2).toNNReal)).real (Iic x) = Window.normalCDF (x/σ) := by
  have hh := gaussianReal_map_const_mul (μ := 0) (v := 1) σ
  simp only [mul_zero,mul_one] at hh
  have hv : (⟨σ^2,sq_nonneg σ⟩ : ℝ≥0) = (σ^2).toNNReal :=
    NNReal.eq (Real.coe_toNNReal _ (sq_nonneg σ)).symm
  have he : (gaussianReal 0 ((σ^2).toNNReal)) = (gaussianReal 0 1).map (fun y => σ*y) := by
    rw [← hv]
    exact hh.symm
  have hm : Measurable (fun y : ℝ => σ*y) := measurable_const.mul measurable_id
  rw [he,measureReal_def,Measure.map_apply hm measurableSet_Iic]
  have hset : (fun y : ℝ => σ*y) ⁻¹' Iic x = Iic (x/σ) := by
    ext y
    change σ*y ≤ x ↔ y ≤ x/σ
    rw [le_div_iff₀ hσ,mul_comm]
  rw [hset]
  rfl

set_option maxHeartbeats 750000 in
private theorem disjoint_score_projection_limit
    {q : ℕ} (N d : ℕ → ℕ) (v : (k : ℕ) → Fin (N k) → ℝ)
    (hqd : ∀ k, q*d k ≤ N k) (hN : ∀ k, 1 < N k) (hd : ∀ k, 0 < d k)
    (hv : ∀ k, Window.Centered (v k))
    (hnorm : ∀ k, (d k:ℝ)*(∑ i, (v k i)^2)/((N k:ℝ)-1) = 1)
    (hratio : Tendsto (fun k => (d k:ℝ)/(N k:ℝ)) atTop (𝓝 0))
    (hmax : Tendsto (fun k => Window.maxAbs (v k)) atTop (𝓝 0))
    (t : EuclideanSpace ℝ (Fin q)) (x : ℝ) :
    Tendsto (fun k => ((disjointScoreLaw (hqd k) (v k) :
      Measure (EuclideanSpace ℝ (Fin q))).map (fun y => inner ℝ y t)).real (Iic x)) atTop
    (𝓝 (((stdGaussian (EuclideanSpace ℝ (Fin q))).map (fun y => inner ℝ y t)).real (Iic x))) := by
  classical
  by_cases ht : t = 0
  · subst t
    simp only [inner_zero_right,Measure.map_const,measure_univ,one_smul]
    exact tendsto_const_nhds
  have hs : (∑ i, (t i)^2) = ‖t‖^2 := by
    rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,Pi.star_apply,RCLike.star_def,RCLike.conj_to_real,pow_two]
  have hσ : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hsum : 0 < ∑ i, (t i)^2 := hs.symm ▸ sq_pos_of_pos hσ
  rw [gaussian_projection_map,gaussian_scaled_cdf _ hσ]
  simp_rw [disjointScoreLaw_projection]
  have hlim := disjoint_score_linear_normal_limit q (fun i => t i) (1+‖t‖)
    (by positivity) (fun i => (by simpa using PiLp.norm_apply_le t i : |t i| ≤ ‖t‖).trans
      (le_add_of_nonneg_left zero_le_one)) hsum N d v hqd hN hd hv hnorm hratio hmax x
  simpa only [hs,Real.sqrt_sq (norm_nonneg _)] using hlim


/-- The centred vector of fixed disjoint-row scores converges to the
standard multivariate Gaussian. The sampling spaces may vary. -/
theorem disjoint_row_score_joint_limit
    (q : ℕ) (N d : ℕ → ℕ) (v : (k : ℕ) → Fin (N k) → ℝ)
    (hqd : ∀ k, q*d k ≤ N k) (hN : ∀ k, 1 < N k) (hd : ∀ k, 0 < d k)
    (hv : ∀ k, Window.Centered (v k))
    (hnorm : ∀ k, (d k:ℝ)*(∑ i, (v k i)^2)/((N k:ℝ)-1) = 1)
    (hratio : Tendsto (fun k => (d k:ℝ)/(N k:ℝ)) atTop (𝓝 0))
    (hmax : Tendsto (fun k => Window.maxAbs (v k)) atTop (𝓝 0)) :
    Tendsto (fun k => disjointScoreLaw (hqd k) (v k)) atTop
      (𝓝 (⟨stdGaussian (EuclideanSpace ℝ (Fin q)),inferInstance⟩ : ProbabilityMeasure _)) := by
  exact probability_tendsto_of_projection_cdfs
    (fun k => disjointScoreLaw (hqd k) (v k))
    (⟨stdGaussian (EuclideanSpace ℝ (Fin q)),inferInstance⟩ : ProbabilityMeasure _)
    (disjoint_score_projection_limit N d v hqd hN hd hv hnorm hratio hmax)

end
end WindowMerge
