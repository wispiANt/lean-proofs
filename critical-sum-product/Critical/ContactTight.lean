module
public import Critical.Coupling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

variable {L : ℝ} {ν : Measure (Joint r)}

def negScore (p : Fin r → ℝ) (P : Data r) (i : Fin r) (x : Ω) :=
  -(σ (p i)*Function.invFun Φ (terminal p P i x))

theorem neg_meas (p : Fin r → ℝ) (P : Data r) (i) : Measurable (negScore p P i) :=
  (measurable_const.mul (inv_meas.comp (terminal_meas _ _ _))).neg

theorem neg_eq (g : Positive p t P L) (i x) :
    density p P i x * negScore p P i x =
      index (terminal p P i x) * (-Function.invFun Φ (terminal p P i x))/P 0 i ∅ := by
  have a := (sigma_pos (g.hp.valid i)).ne'
  unfold density negScore
  field_simp

theorem neg_int (g : Positive p t P L) (i) :
    Integrable (negScore p P i) (marginal p P L i) := by
  rw [marginal,integrable_withDensity_iff_integrable_smul'
    ((density_meas p P i).div_const L).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (g.nonneg i _),smul_eq_mul,div_mul_eq_mul_div,neg_eq g]
  apply Integrable.div_const
  apply Integrable.div_const
  refine (integrable_const (φ 0)).mono' ((index_meas.comp (terminal_meas p P i)).mul
    (inv_meas.comp (terminal_meas p P i)).neg).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  simp only [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (index_nonneg _)]
  unfold index
  split
  · rw [mul_comm]; exact phi_decay _
  simp [(phi_pos 0).le]

theorem scale_test (g : Positive p t P L) :
    (∑ i, ∫ x, negScore p P i x ∂marginal p P L i) ≤ 0 := by
  have a : Allowed t (0 : Cells r 0) := by intro A _; simp
  have z := first_order g.hp g.adm g.opt a (-1)
  simp only [Pi.zero_apply,zero_div,add_zero,neg_one_mul] at z
  simp_rw [g.expectation,neg_eq g,integral_div,← sum_div]
  exact div_nonpos_of_nonpos_of_nonneg z g.pos.le

theorem Coupling.ac (w : Coupling p t P L ν) (i) :
    ν.map (fun x => x i) ≪ law (p i) := by rw [w.marg]; exact marginal_ac _ _ _ _

theorem Coupling.interior (w : Coupling p t P L ν) :
    ∀ᵐ x ∂ν, ∀ i, terminal p P i (x i) ∈ interiorMass := by
  refine ae_all_iff.mpr fun i => ae_of_ae_map (μ := ν) (p := fun x => terminal p P i x ∈ interiorMass) (measurable_pi_apply i).aemeasurable ?_
  rw [w.marg]
  exact Positive.inside i

theorem tight (g : Positive p t P L) (w : Coupling p t P L ν) :
    ∀ᵐ x ∂ν, (∑ i, σ (p i)*Function.invFun Φ (terminal p P i (x i))) = 0 := by
  let f := fun i (x : Joint r) => negScore p P i (x i)
  have a (i) : Integrable (f i) ν := by
    apply (integrable_map_measure (neg_meas p P i).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp
    rw [w.marg]; exact neg_int g i
  have q : 0 ≤ᵐ[ν] fun x => ∑ i, f i x := by
    filter_upwards [cone_ae g.hp g.adm ν w.ac,w.covers,w.interior] with x h b m
    simp only [f,negScore,sum_neg_distrib,Pi.zero_apply,neg_nonneg]
    exact (h b).total g.hp m
  have z : (∫ x, ∑ i, f i x ∂ν) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae q)
    rw [integral_finsetSum _ fun i _ => a i]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (scale_test g)
    rw [← w.marg i,integral_map (measurable_pi_apply i).aemeasurable
      (neg_meas p P i).aestronglyMeasurable]
  have e := (integral_eq_zero_iff_of_nonneg_ae q (integrable_finsetSum _ fun i _ => a i)).mp z
  filter_upwards [e] with x hx
  simpa only [f,negScore,sum_neg_distrib,Pi.zero_apply,neg_eq_zero] using hx
end Critical.Contact
