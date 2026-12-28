module

public import FixedProof.Compose.GaussBar
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators Pointwise

namespace Last.Comp

variable {r : ℕ}

/-- A common nonnegative spatial weight gives an admissible linear system. -/
theorem linear_smo {W : (Fin r → ℝ) → ℝ} {C : ℝ} (hW : Wt 3 W C) :
    Smo (fun z x => z * W x) C := by
  constructor
  · exact (hW.smul 0).mono (by simpa using hW.C0)
  · intro z z'
    convert hW.smul (z - z') using 1
    · funext x
      ring
    · ring

theorem linear_admissible {W : (Fin r → ℝ) → ℝ} (hW : ∀ x, 0 ≤ W x)
    (x : Fin r → ℝ) {z : Fin r → ℝ} (hz : ∑ i, z i ≤ 0) :
    ∑ i, z i * W x ≤ 0 := by
  rw [← sum_mul]
  exact mul_nonpos_of_nonpos_of_nonneg hz (hW x)

/-- Normalization of the radial weight at the free energy of the designation. -/
theorem barP_linear_gaussian {a Q : ℝ} (hr : 2 ≤ r) (hQ : 0 ≤ Q)
    (i j : Fin r) (hkap : 0 < kap j a Q) (s z y : ℝ) :
    barP i Q (fun x => z * (s / kap j a Q * gw a x)) y =
      z * (s * Real.exp (-a * (r / ((r : ℝ) - 1)) * y ^ 2)) := by
  have fact : (fun x : Fin r → ℝ => z * (s / kap j a Q * gw a x)) =
      fun x => (z * (s / kap j a Q)) * gw a x := by
    funext x
    ring
  rw [fact]
  change (∫ g, (z * (s / kap j a Q)) * gw a (fill i Q y g)
    ∂Measure.pi (fun _ : Fin r => ProbabilityTheory.gaussianReal 0 1)) = _
  rw [integral_const_mul]
  change z * (s / kap j a Q) * barP i Q (gw a) y = _
  rw [barP_gw hr hQ, kap_swap i j]
  field_simp [hkap.ne']

end Last.Comp

namespace Last.Comp

open ProbabilityTheory

/-- The normalizing denominator is uniformly bounded below on bounded energies. -/
theorem exp_le_kap {r : ℕ} (i : Fin r) {a Q : ℝ} (ha : 0 ≤ a) (hQ : 0 ≤ Q) :
    Real.exp (-a * Q) ≤ kap i a Q := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  let μ := Measure.pi fun _ : Fin r => gaussianReal 0 1
  have jS : Integrable (fun g : Fin r → ℝ => ∑ l, g l ^ 2) μ :=
    integrable_finsetSum _ fun l _ => int_sq' l
  have mS : Measurable (fun g : Fin r → ℝ => SS i g) := by unfold SS gbar; fun_prop
  have iS : Integrable (fun g => SS i g) μ :=
    jS.mono' mS.aestronglyMeasurable (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
      exact SS_le i g)
  have bS : ∫ g, SS i g ∂μ ≤ r := calc
    _ ≤ ∫ g, ∑ l, g l ^ 2 ∂μ := integral_mono iS jS (SS_le i)
    _ = r := by rw [integral_finsetSum _ fun l _ => int_sq' l]; simp [int_sq]
  let F := fun g => (-a * (Q / r)) * SS i g
  have iF : Integrable F μ := iS.const_mul _
  have iE : Integrable (Real.exp ∘ F) μ :=
    (integrable_const 1).mono' (Real.continuous_exp.measurable.comp
      (measurable_const.mul mS)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, Function.comp_apply, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr ha) (by positivity)) (sum_nonneg fun _ _ => sq_nonneg _)))
  have j := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) iF iE
  have hF : -a * Q ≤ ∫ g, F g ∂μ := by
    change -a * Q ≤ ∫ g, (-a * (Q / r)) * SS i g ∂μ
    rw [integral_const_mul]
    calc
      _ = (-a * (Q / r)) * r := by field_simp [r0.ne']
      _ ≤ _ := mul_le_mul_of_nonpos_left bS
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (by positivity))
  refine (Real.exp_le_exp.mpr hF).trans ?_
  simpa only [kap, F, mul_assoc] using j

end Last.Comp
