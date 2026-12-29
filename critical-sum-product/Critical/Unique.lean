module
public import Critical.Strict
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open ProbabilityTheory MeasureTheory Finset Filter Topology Real
namespace Critical

theorem phi_deriv (x : ℝ) : HasDerivAt φ (-x*φ x) x := by
  simp only [φ,gaussianPDFReal_def,NNReal.coe_one,sub_zero,mul_one]
  convert (((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp).const_mul (√(2*π))⁻¹ using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

theorem mills (x : ℝ) : 0 < φ x + x * Φ x := by
  let f := fun y => φ y + x * Φ y
  have h : StrictMonoOn f (Set.Iic x) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic x) (phi_cont.add (Phi_cont.const_mul x)).continuousOn
    rw [interior_Iic]
    intro y hy
    rw [((phi_deriv y).add ((Phi_deriv y).const_mul x)).deriv]
    linarith [mul_pos (sub_pos.mpr (show y < x from hy)) (phi_pos y)]
  have l : Tendsto (fun a => x * Φ a) atBot (𝓝 0) := by
    simpa only [Φ,mul_zero] using (tendsto_cdf_atBot (gaussianReal 0 1)).const_mul x
  apply lt_of_le_of_lt _ (h (show x-1 ≤ x by linarith) le_rfl (show x-1 < x by linarith))
  apply le_of_tendsto l
  filter_upwards [eventually_lt_atBot (x-1)] with a ha
  exact le_trans (le_add_of_nonneg_left (phi_pos a).le)
    (h (show a ≤ x by linarith) (show x-1 ≤ x by linarith) ha).le

theorem logPhi_concave : StrictConcaveOn ℝ Set.univ (fun x => log (Φ x)) := by
  apply StrictAnti.strictConcaveOn_univ_of_deriv (Phi_cont.log fun x => (Phi_mem x).1.ne')
  have e : deriv (fun x => log (Φ x)) = fun x => φ x/Φ x :=
    funext fun x => ((Phi_deriv x).log (Phi_mem x).1.ne').deriv
  rw [e]
  apply strictAnti_of_deriv_neg
  intro x
  change deriv (φ / Φ) x < 0
  rw [((phi_deriv x).div (Phi_deriv x) (Phi_mem x).1.ne').deriv]
  exact div_neg_of_neg_of_pos (by linarith [mul_pos (phi_pos x) (mills x)])
    (sq_pos_of_pos (Phi_mem x).1)

variable {r : ℕ} {p c d : Fin r → ℝ}

theorem log_gaussian (p c : Fin r → ℝ) :
    log (gaussian p c) = ∑ i, log (Φ (c i / σ (p i))) :=
  Real.log_prod fun _i _ => (Phi_mem _).1.ne'

theorem gaussian_unique (hp : Parameters p) (hc : ∑ i, c i = 0) (hd : ∑ i, d i = 0)
    (gc : gaussian p c = G p) (gd : gaussian p d = G p) : c = d := by
  by_contra h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  let m := fun i => (1/2:ℝ)*c i + (1/2:ℝ)*d i
  have hm : ∑ i, m i = 0 := by simp [m,sum_add_distrib,← mul_sum,hc,hd]
  have l := log_le_log (show 0 < gaussian p m from prod_pos fun i _ => (Phi_mem _).1)
    (gaussian_le_G hm p)
  have s : (1/2:ℝ)*log (gaussian p c) + (1/2:ℝ)*log (gaussian p d) < log (gaussian p m) := by
    rw [log_gaussian,log_gaussian,log_gaussian,mul_sum,mul_sum,← sum_add_distrib]
    have e (i) : m i / σ (p i) = (1/2:ℝ) • (c i / σ (p i)) + (1/2:ℝ) • (d i / σ (p i)) := by
      simp only [smul_eq_mul,m]; ring
    simp_rw [e]
    apply sum_lt_sum
    · intro i _
      exact logPhi_concave.concaveOn.2 (Set.mem_univ _) (Set.mem_univ _)
        (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    refine ⟨j,mem_univ _,?_⟩
    exact logPhi_concave.2 (Set.mem_univ _) (Set.mem_univ _)
      (show c j / σ (p j) ≠ d j / σ (p j) from
        fun a => hj ((div_left_inj₀ (sigma_pos (hp.valid j)).ne').mp a))
      (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  rw [gc,gd] at s
  linarith
end Critical
