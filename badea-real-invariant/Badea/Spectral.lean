module

public import Badea.Transfer
public import Badea.Obstruction
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars

@[expose] public section

/-! The spectrum of the real pair model after complexification.
The max norm is an auxiliary real Banach norm. Its interaction with complex
scalars costs a factor of two, which disappears in the root test. -/

open Filter Topology

namespace Badea

private theorem nonunit_of_root {A : Type*} [NormedRing A] [NormOneClass A] (a : A)
    (ht : Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1/(n:ℝ))) atTop (𝓝 0)) : ¬ IsUnit a := by
  rintro ⟨u,rfl⟩
  have h := ht.const_mul ‖(↑u⁻¹ : A)‖
  rw [mul_zero] at h
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds zero_lt_one))).exists
  have hpow := pow_lt_one₀ (by positivity) hn' hn.ne'
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne'] at hpow
  have hle := (norm_mul_le (↑u⁻¹ ^ n : A) ((u : A) ^ n)).trans
    (mul_le_mul_of_nonneg_right (norm_pow_le _ _) (norm_nonneg _))
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow,
    Units.inv_mul, norm_one] at hle
  exact hpow.not_ge hle

section Restriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℂ E]
    [IsScalarTower ℝ ℂ E]

private theorem unit_restrict (A : E →L[ℂ] E) :
    IsUnit (A.restrictScalars ℝ) ↔ IsUnit A := by
  constructor
  · intro hu
    let B := (↑hu.unit⁻¹ : E →L[ℝ] E)
    have h₁ (x : E) : A (B x) = x := by
      change (A.restrictScalars ℝ * ↑hu.unit⁻¹) x = x
      rw [hu.mul_val_inv, one_apply_eq_self]
    have h₂ (x : E) : B (A x) = x := by
      change ((↑hu.unit⁻¹ : E →L[ℝ] E) * A.restrictScalars ℝ) x = x
      rw [hu.val_inv_mul, one_apply_eq_self]
    let C : E →L[ℂ] E :=
      { toFun := B
        map_add' := B.map_add
        map_smul' := by
          intro z x
          apply Function.LeftInverse.injective h₂
          rw [h₁, RingHom.id_apply, map_smul, h₁]
        cont := B.continuous }
    exact isUnit_iff_exists.mpr ⟨C, ContinuousLinearMap.ext h₁, ContinuousLinearMap.ext h₂⟩
  · intro hu
    obtain ⟨B,h₁,h₂⟩ := isUnit_iff_exists.mp hu
    refine isUnit_iff_exists.mpr ⟨B.restrictScalars ℝ, ?_, ?_⟩
    · exact congrArg (ContinuousLinearMap.restrictScalars ℝ) h₁
    · exact congrArg (ContinuousLinearMap.restrictScalars ℝ) h₂

private theorem restrict_pow (A : E →L[ℂ] E) (n : ℕ) :
    (A ^ n).restrictScalars ℝ = (A.restrictScalars ℝ) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    rfl

variable [ContinuousConstSMul ℂ E] [CompleteSpace E]

private theorem spectral_bound
    (hs : ∀ (z : ℂ) (x : E), ‖z • x‖ ≤ 2 * ‖z‖ * ‖x‖)
    (A : E →L[ℂ] E) {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    ‖z‖ ≤ 2 * ‖A.restrictScalars ℝ‖ := by
  by_contra! h
  have hzp : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) h
  have hz0 := norm_pos_iff.mp hzp
  have hm : ‖(z⁻¹ • A).restrictScalars ℝ‖ ≤ 2 * ‖z⁻¹‖ * ‖A.restrictScalars ℝ‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [mul_assoc]
    exact (hs z⁻¹ (A x)).trans
      (mul_le_mul_of_nonneg_left ((A.restrictScalars ℝ).le_opNorm x) (by positivity))
  have hlt : ‖(z⁻¹ • A).restrictScalars ℝ‖ < 1 := by
    apply hm.trans_lt
    rw [norm_inv, mul_comm (2:ℝ), mul_assoc, inv_mul_lt_iff₀ hzp, mul_one]
    exact h
  have hu : IsUnit (1 - z⁻¹ • A) :=
    (unit_restrict _).mp (isUnit_one_sub_of_norm_lt_one hlt)
  apply spectrum.mem_iff.mp hz
  have hu' := (IsUnit.map (algebraMap ℂ (E →L[ℂ] E)) hz0.isUnit).mul hu
  rwa [mul_sub, mul_one, ← Algebra.smul_def, smul_inv_smul₀ hz0] at hu'

private theorem spectrum_zero [Nontrivial E]
    (hs : ∀ (z : ℂ) (x : E), ‖z • x‖ ≤ 2 * ‖z‖ * ‖x‖)
    (A : E →L[ℂ] E)
    (ht : Tendsto (fun n : ℕ => ‖A.restrictScalars ℝ ^ n‖ ^ (1/(n:ℝ))) atTop (𝓝 0)) :
    spectrum ℂ A = {0} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    (spectrum.zero_mem ℂ fun hu => nonunit_of_root _ ht ((unit_restrict A).mpr hu)))
  intro z hz
  change z = 0
  by_contra hz0
  have h := ht.const_mul 2
  rw [mul_zero] at h
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop 0).and
    (h.eventually (gt_mem_nhds (norm_pos_iff.mpr hz0)))).exists
  have hpow := pow_lt_pow_left₀ hn' (by positivity) hn.ne'
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne'] at hpow
  have hle := spectral_bound hs (A ^ n) (spectrum.pow_mem_pow A n hz)
  rw [norm_pow, restrict_pow] at hle
  exact hpow.not_ge (hle.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num) hn.ne') (norm_nonneg _)))

end Restriction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem pair_bound :
    letI := pairModule H
    ∀ (z : ℂ) (x : H × H), ‖z • x‖ ≤ 2 * ‖z‖ * ‖x‖ := by
  let _ := pairModule H
  intro z x
  change ‖(z.re • x.1 - z.im • x.2, z.im • x.1 + z.re • x.2)‖ ≤ _
  have aux {a : ℝ} {y : H} (ha : |a| ≤ ‖z‖) (hy : ‖y‖ ≤ ‖x‖) :
      ‖a • y‖ ≤ ‖z‖ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ha hy (norm_nonneg _) (norm_nonneg _)
  have hx : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
  have hy : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  rw [Prod.norm_def, mul_assoc, two_mul]
  exact max_le
    ((norm_sub_le _ _).trans (add_le_add (aux z.abs_re_le_norm hx) (aux z.abs_im_le_norm hy)))
    ((norm_add_le _ _).trans (add_le_add (aux z.abs_im_le_norm hx) (aux z.abs_re_le_norm hy)))

/-- Quasinilpotence on the real space gives the singleton spectrum on the
complexification equipped with its usual product topology. -/
theorem complexification_spectrum [CompleteSpace H] [Nontrivial H]
    (T : H →L[ℝ] H)
    (ht : Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1/(n:ℝ))) atTop (𝓝 0)) :
    letI := pairModule H
    letI := pairContinuous H
    ∀ U : H × H →L[ℂ] H × H, (∀ x y, U (x,y) = (T x,T y)) → spectrum ℂ U = {0} := by
  let _ := pairModule H
  let _ := pairContinuous H
  let _ : IsScalarTower ℝ ℂ (H × H) := IsScalarTower.of_algebraMap_smul (by
    intro r x
    change ((r : ℂ).re • x.1 - (r : ℂ).im • x.2,
      (r : ℂ).im • x.1 + (r : ℂ).re • x.2) = (r • x.1, r • x.2)
    simp)
  intro U hU
  have hu : U.restrictScalars ℝ = T.prodMap T := by
    apply ContinuousLinearMap.ext
    rintro ⟨x,y⟩
    exact hU x y
  apply spectrum_zero pair_bound
  simp_rw [hu, pair_power_norm]
  exact ht

end Badea
