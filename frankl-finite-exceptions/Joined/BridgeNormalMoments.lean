module

public import Joined.BridgeGaussianMax
public import Joined.BridgeInfiniteCoordinates

@[expose] public section

/-! Exponential moments of the squared midpoint normals over a path. -/

open Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

private theorem bridge_normal_square_tail (t : ℝ) (ht : 0 ≤ t) :
    gaussianReal 0 1 {x : ℝ | t < x^2} ≤ ENNReal.ofReal (2*Real.exp (-(t/2))) := by
  by_cases h : 0 < t
  · let X (_ : ℕ) (x : ℝ) := x
    let μ := gaussianReal 0 1
    -- The two one-sided Chernoff bounds require only the law of one coordinate.
    have hμ (s : ℝ) : mgf id μ s = Real.exp (s^2/2) := by
      simp [μ,mgf_id_gaussianReal]
    let q := Real.sqrt t
    have hq : 0 < q := Real.sqrt_pos.mpr h
    have he₁ : μ {x | q ≤ x} ≤ ENNReal.ofReal (Real.exp (-(t/2))) := by
      have hi : Integrable (fun x : ℝ => Real.exp (q*x)) μ := integrable_exp_mul_gaussianReal _
      have hl := measure_ge_le_exp_mul_mgf (X := id) q hq.le hi
      change μ.real {x | q ≤ x} ≤ _ at hl
      rw [hμ,← Real.exp_add,show -q*q+q^2/2 = -(t/2) by nlinarith [Real.sq_sqrt ht]] at hl
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hl
    have he₂ : μ {x | x ≤ -q} ≤ ENNReal.ofReal (Real.exp (-(t/2))) := by
      have hi : Integrable (fun x : ℝ => Real.exp ((-q)*x)) μ := integrable_exp_mul_gaussianReal _
      have hl := measure_le_le_exp_mul_mgf (X := id) (-q) (neg_nonpos.mpr hq.le) hi
      change μ.real {x | x ≤ -q} ≤ _ at hl
      rw [hμ,← Real.exp_add,show -(-q)*(-q)+(-q)^2/2 = -(t/2) by nlinarith [Real.sq_sqrt ht]] at hl
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hl
    have hset : {x : ℝ | t < x^2} ⊆ {x | q ≤ x} ∪ {x | x ≤ -q} := by
      intro x hx
      have hx' : q < |x| := by
        by_contra! hh
        have hsq := pow_le_pow_left₀ (abs_nonneg x) hh 2
        rw [sq_abs,Real.sq_sqrt ht] at hsq
        exact (not_lt_of_ge hsq) hx
      rw [abs_eq_max_neg,lt_max_iff] at hx'
      exact hx'.elim (fun h => Or.inl h.le) (fun h => Or.inr (by simpa only [Set.mem_ofPred_eq,neg_neg] using neg_le_neg h.le))
    refine (measure_mono hset).trans ((measure_union_le _ _).trans ((add_le_add he₁ he₂).trans_eq ?_))
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),two_mul]
  · have ht' : t = 0 := le_antisymm (not_lt.mp h) ht
    rw [ht']
    norm_num
    calc
      _ ≤ gaussianReal 0 1 Set.univ := measure_mono (Set.subset_univ _)
      _ ≤ 2 := by simp

theorem bridge_path_gaussian_square_mgf (e : ℕ → ℕ) (he : Injective e)
    (n : ℕ) (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 9)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/72) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (s*(∑ i ∈ range n, v i*(w (e i))^2)))
      ∂Measure.infinitePi gams) ≤
        ENNReal.ofReal (Real.exp (6*s*(∑ i ∈ range n, v i))) := by
  let X (i : ℕ) (w : ℕ → ℝ) := (w (e i))^2
  have hm (i : ℕ) : Measurable (X i) := (measurable_pi_apply (e i)).pow_const _
  have hp (i j : ℕ) (hij : i < j) (w : ℕ → ℝ) (x : ℝ) :
      X i (update w (e j) x) = X i w := by
    unfold X
    rw [update_of_ne (fun h => hij.ne (he h))]
  have ht (i : ℕ) (w : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
      gams (e i) {z | t < X i (update w (e i) z)} ≤ ENNReal.ofReal (2*Real.exp (-(t/2))) := by
    simpa only [X,update_self] using bridge_normal_square_tail t ht
  let F (w : ℕ → ℝ) := ENNReal.ofReal (Real.exp (s*(∑ i ∈ range n, v i*X i w)))
  have hF : Measurable F := (Real.continuous_exp.measurable.comp
    ((Finset.measurable_sum _ fun i _ => (hm i).const_mul (v i)).const_mul s)).ennreal_ofReal
  have hloc (w z : ℕ → ℝ) (hz : ∀ i ∈ (range n).image e, w i = z i) : F w = F z := by
    unfold F
    congr 3
    exact sum_congr rfl (fun i hi => by unfold X; rw [hz _ (mem_image_of_mem _ hi)])
  exact (bridge_lintegral_infinitePi gams ((range n).image e) F hF 0 hloc).trans_le
    (bridge_weighted_innovation_exp gams e he X v hm (fun _ _ => sq_nonneg _) hp ht hv s hs hs' n 0)

end Diffuse
