module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation

@[expose] public section

open Set MeasureTheory Real
namespace Nikiforov.Balanced

/-- The scalar kernel with exponent a = (p-2)/2. Mathlib's integral
representation (F. Dupuis) includes the zero-eigenvalue case. -/
theorem kernel {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      IntegrableOn (fun t : ℝ => t^(a-1)*x/(t+x)) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, t^(a-1)*x/(t+x)) = x^a*C := by
  refine ⟨_, integral_rpowIntegrand₀₁_one_pos ha, fun x hx => ?_⟩
  have he : EqOn (fun t => rpowIntegrand₀₁ a t x)
      (fun t : ℝ => t^(a-1)*x/(t+x)) (Ioi 0) :=
    fun _ ht => rpowIntegrand₀₁_eq_pow_div ha (le_of_lt ht) hx
  exact ⟨(integrableOn_rpowIntegrand₀₁_Ioi ha hx).congr_fun he measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi he.symm).trans
      (integral_rpowIntegrand₀₁_eq_rpow_mul_const ha hx)⟩

/-- Integrate the signed resolvent sum. No sign restriction on individual weights. -/
theorem transfer_of_resolvent {ι : Type*} [Fintype ι] (w l : ι → ℝ)
    {p : ℝ} (hp : 2 < p) (hu : p < 4)
    (h : ∀ t : ℝ, 0 < t → 0 < ∑ i, w i * l i ^ 2 / (t+l i ^ 2)) :
    0 < ∑ i, w i * |l i|^(p-2) := by
  let a := (p-2)/2
  obtain ⟨C,hC,hk⟩ := kernel (a := a) ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  let F := fun (i : ι) (t : ℝ) => w i * (t^(a-1)*l i ^ 2/(t+l i ^ 2))
  have hi : ∀ i ∈ Finset.univ, IntegrableOn (F i) (Ioi 0) :=
    fun i _ => (hk _ (sq_nonneg (l i))).1.const_mul _
  have hpos (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : 0 < ∑ i, F i t := by
    convert mul_pos (Real.rpow_pos_of_pos (mem_Ioi.mp ht) (a-1)) (h t ht) using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp [F]; ring
  have hsum : 0 < ∫ t in Ioi (0:ℝ), ∑ i, F i t := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      (integrable_finsetSum Finset.univ hi)).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hpos t ht).le
    exact lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (show (Ioi (0:ℝ)).Nonempty from nonempty_Ioi))
      (measure_mono fun t ht => ⟨(hpos t ht).ne',ht⟩)
  rw [integral_finsetSum _ hi] at hsum
  apply pos_of_mul_pos_left _ hC.le
  rw [Finset.sum_mul]
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp [F]
  rw [integral_const_mul, (hk _ (sq_nonneg _)).2, ← sq_abs,
    ← Real.rpow_natCast_mul (abs_nonneg _), Nat.cast_ofNat,
    show 2*a = p-2 by dsimp [a]; ring, mul_assoc]

end Nikiforov.Balanced
