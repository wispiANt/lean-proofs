module

public import Joined.G4Half.Nondeg
public import Joined.G4Half.ScoreLip
public import Joined.G4Half.Spectral
public import Joined.PriceNoiseDensity

@[expose] public section

/-! The linear part of the score at time `s₁`: approximation, lower bound, direction. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {r : ℕ}

/-- The time `s₁`. -/
noncomputable def tm (r : ℕ) : ℝ := (1 - rho r) / 2

/-- The score at time `s₁`. -/
noncomputable def us (r : ℕ) (A : Set E) (x : E) : ℝ := score A (1 - tm r) (√(tm r) • x)

lemma tm_pos (hr : 3 ≤ r) : 0 < tm r := by have := rho_le hr; unfold tm; linarith

lemma tm_le (hr : 3 ≤ r) : tm r ≤ 1 / 2 := by
  have := rho_pos (show 2 ≤ r by omega); unfold tm; linarith

lemma one_sub_tm : 1 - tm r = (1 + rho r) / 2 := by unfold tm; ring

lemma L1_le {f : E → ℝ} (hf : MemLp f 2 (stdGaussian E)) :
    ∫ x, |f x| ∂(stdGaussian E) ≤ √(∫ x, f x ^ 2 ∂(stdGaussian E)) := by
  have h := cs hf.norm (memLp_const (μ := stdGaussian E) (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, norm_eq_abs,
    sq_abs] at h
  exact le_sqrt_of_sq_le h

lemma abs_Phi_sub (v : ℝ) : |2 * Phi v - 1| ≤ |v| := by
  have hφ : ∀ t, phi t ≤ 1 / 2 := by
    intro t
    refine (phi_le_of_abs_le (x := 0) (y := t) (by simp)).trans ?_
    rw [phi_eq]
    have : (2 : ℝ) ≤ √(2 * π) := by
      rw [le_sqrt (by norm_num) (by positivity)]; nlinarith [pi_gt_three]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      exp_zero, mul_one]
    rw [one_div]; exact inv_anti₀ (by norm_num) this
  have key : ∀ x : ℝ, 0 ≤ x → 0 ≤ 2 * Phi x - 1 ∧ 2 * Phi x - 1 ≤ x := by
    intro x hx
    have h1 := Phi_sub (a := 0) (b := x)
    have h2 : ∫ t in (0 : ℝ)..x, phi t ≤ ∫ _t in (0 : ℝ)..x, (1 / 2 : ℝ) :=
      intervalIntegral.integral_mono_on hx (continuous_phi.intervalIntegrable _ _) (by simp)
        fun t _ ↦ hφ t
    have h3 := strictMono_Phi.monotone hx
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    rw [Phi_zero] at h1 h3
    constructor <;> linarith
  rcases le_total 0 v with hv | hv
  · obtain ⟨h1, h2⟩ := key v hv
    rwa [abs_of_nonneg h1, abs_of_nonneg hv]
  · obtain ⟨h1, h2⟩ := key (-v) (by linarith)
    rw [Phi_neg] at h1 h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hv]; linarith

/-- The linear part has nonnegative product with increasing directions. -/
lemma linear_nonneg (hr : 3 ≤ r) {A : Set E} (hA : MeasurableSet A)
    (h0 : 0 < (stdGaussian E).real A) (h1 : (stdGaussian E).real A < 1)
    (hu : MemLp (us r A) 2 (stdGaussian E)) {b v : E}
    (hb : ∫ x, us r A x * ⟪v, x⟫ ∂(stdGaussian E) = ⟪b, v⟫)
    (hv : ∀ x ∈ A, ∀ t : ℝ, 0 ≤ t → x + t • v ∈ A) : 0 ≤ ⟪b, v⟫ := by
  have hr2 : 2 ≤ r := by omega
  have ht : 0 < 1 - tm r := by have := tm_le hr; linarith
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have mono : ∀ (x : E) (t : ℝ), 0 ≤ t → us r A x ≤ us r A (x + t • v) := by
    intro x t ht0
    unfold us score
    set S := {z : E | √(tm r) • x + √(1 - tm r) • z ∈ A} with hS
    set S' := {z : E | √(tm r) • (x + t • v) + √(1 - tm r) • z ∈ A} with hS'
    have hsub : S ⊆ S' := by
      intro z hz
      have := hv _ hz (√(tm r) * t) (by positivity)
      rw [hS', mem_ofPred_eq]
      convert this using 1
      module
    have p1 := heat_ind_pos hA h0 ht (√(tm r) • x)
    have p2 := heat_ind_lt_one hA h1 ht (√(tm r) • x)
    have q1 := heat_ind_pos hA h0 ht (√(tm r) • (x + t • v))
    have q2 := heat_ind_lt_one hA h1 ht (√(tm r) • (x + t • v))
    rw [heat_ind hA] at p1 p2 q1 q2
    rw [probit_le_iff p1 p2, Phi_probit q1 q2]
    exact measureReal_mono hsub
  set R := (Submodule.span ℝ {v})ᗮ.reflection with hR
  have hRx : ∀ x, R x = x - (2 * (⟪v, x⟫ / ‖v‖ ^ 2)) • v := by
    intro x
    rw [hR, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp only [RCLike.ofReal_real_eq_id, id]
    module
  have hvR : ∀ x, ⟪v, R x⟫ = -⟪v, x⟫ := by
    intro x
    rw [hRx, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp; ring
  have hle : ∀ x, 0 ≤ (us r A x - us r A (R x)) * ⟪v, x⟫ := by
    intro x
    rcases le_total 0 ⟪v, x⟫ with h | h
    · have h2 := mono (R x) (2 * (⟪v, x⟫ / ‖v‖ ^ 2)) (by positivity)
      rw [hRx, sub_add_cancel] at h2
      rw [hRx]
      exact mul_nonneg (by linarith) h
    · have h2 := mono x (-(2 * (⟪v, x⟫ / ‖v‖ ^ 2))) (by
        have := div_nonpos_of_nonpos_of_nonneg h (sq_nonneg ‖v‖); linarith)
      rw [neg_smul, ← sub_eq_add_neg, ← hRx] at h2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h
  have hRp : MeasurePreserving R (stdGaussian E) (stdGaussian E) :=
    ⟨R.continuous.measurable, stdGaussian_map R⟩
  have i1 : Integrable (fun x ↦ us r A x * ⟪v, x⟫) (stdGaussian E) :=
    hu.integrable_mul (memLp_inner v)
  have i2 : Integrable (fun x ↦ us r A (R x) * ⟪v, x⟫) (stdGaussian E) :=
    (hu.comp_measurePreserving hRp).integrable_mul (memLp_inner v)
  have h3 : ∫ x, us r A (R x) * ⟪v, x⟫ ∂(stdGaussian E) = -⟪b, v⟫ := by
    have h := integral_map (μ := stdGaussian E) (f := fun x ↦ us r A x * ⟪v, x⟫)
      hRp.aemeasurable (by rw [hRp.map_eq]; exact i1.aestronglyMeasurable)
    rw [hRp.map_eq] at h
    simp only [hvR, mul_neg, integral_neg] at h
    linarith
  have h4 : 0 ≤ ∫ x, (us r A x - us r A (R x)) * ⟪v, x⟫ ∂(stdGaussian E) :=
    integral_nonneg hle
  simp only [sub_mul] at h4
  rw [integral_sub i1 i2, h3, hb] at h4
  linarith

/-- The lower bound of `tau_lower` for a set. -/
lemma us_lower (hr : 3 ≤ r) {A : Set E} (hA : MeasurableSet A)
    (hno : ∀ x : Fin r → E, (∀ i, x i ∈ A) → ∑ i, x i ≠ 0)
    (h0 : 0 < (stdGaussian E).real A) (h1 : (stdGaussian E).real A < 1)
    (hu : MemLp (us r A) 2 (stdGaussian E)) :
    1 ≤ (2 ^ (r + 3) + 1) * ∫ x, |us r A x| ∂(stdGaussian E) := by
  have ht : 0 < 1 - tm r := by have := tm_le hr; linarith
  set F : E → ℝ := fun x ↦ 2 * ind A x - 1 with hF
  have hFm : Measurable F := ((measurable_ind hA).const_mul 2).sub_const 1
  have hFs : ∀ x, F x = 1 ∨ F x = -1 := by
    intro x
    by_cases hx : x ∈ A
    · left; simp only [hF, ind, indicator_of_mem hx]; norm_num
    · right; simp only [hF, ind, indicator_of_notMem hx]; norm_num
  have h2 := tau_lower hr hFm hFs (by
    intro x hx
    by_contra hcon
    push Not at hcon
    refine hno x (fun i ↦ ?_) hx
    by_contra hi
    exact hcon i (by simp only [hF, ind, indicator_of_notMem hi]; norm_num))
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have e : ∀ x : E, sm r F (√((1 - rho r) / 2) • x) = 2 * Phi (us r A x) - 1 := by
    intro x
    unfold us
    rw [Phi_score hA h0 h1 ht, ← heat_ind hA, one_sub_tm]
    have hi : Integrable (fun z : E ↦ ind A (√(tm r) • x + √((1 + rho r) / 2) • z))
        (stdGaussian E) := integrable_sign ((measurable_ind hA).comp (by fun_prop)) fun z ↦ by
      rw [abs_of_nonneg (ind_nonneg A _)]; exact ind_le_one A _
    unfold sm nd heat
    simp only [hF]
    rw [show (1 - rho r) / 2 = tm r from rfl, integral_sub (hi.const_mul 2) (integrable_const 1),
      integral_const_mul]
    simp
  unfold tau
  simp only [e]
  have hui := hu.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ abs_nonneg _) hui.abs
    (Eventually.of_forall fun x ↦ abs_Phi_sub _)

/-- The linear part: approximation, size, direction. -/
theorem lin_part (hr : 3 ≤ r) {A : Set E} (hA : MeasurableSet A)
    (hno : ∀ x : Fin r → E, (∀ i, x i ∈ A) → ∑ i, x i ≠ 0)
    (hA0 : 2 / 5 ≤ (stdGaussian E).real A) (h1 : (stdGaussian E).real A < 1) :
    ∃ b : E, Integrable (fun x ↦ (us r A x - ⟪b, x⟫) ^ 2) (stdGaussian E) ∧
      ∫ x, (us r A x - ⟪b, x⟫) ^ 2 ∂(stdGaussian E) ≤
        nearC r * (1 / 2 - (stdGaussian E).real A) ^ expo r ∧
      1 ≤ (2 ^ (r + 3) + 1) *
        (√(∫ x, (us r A x - ⟪b, x⟫) ^ 2 ∂(stdGaussian E)) + ‖b‖) ∧
      ∀ v : E, (∀ x ∈ A, ∀ t : ℝ, 0 ≤ t → x + t • v ∈ A) → 0 ≤ ⟪b, v⟫ := by
  have hr2 : 2 ≤ r := by omega
  have h0 : 0 < (stdGaussian E).real A := by linarith
  have ht : 0 < 1 - tm r := by have := tm_le hr; linarith
  have hLip := lipschitz_score hA h0 h1 ht (√(tm r))
  have hu : MemLp (us r A) 2 (stdGaussian E) := memLp_lipschitz hLip
  have hum : Measurable (us r A) := hLip.continuous.measurable
  obtain ⟨b, hb, hbi, hbs⟩ := spectral hr hum hu
  refine ⟨b, hbi, ?_, ?_, fun v hv ↦ linear_nonneg hr hA h0 h1 hu (hb v) hv⟩
  · have hs : tm r ≤ 1 - 1 / ((r : ℝ) - 1) := by
      have := rho_le hr
      change tm r ≤ 1 - rho r
      unfold tm; linarith
    exact hbs.trans (near_half_pi hr2 hA hno hA0 (tm_pos hr).le hs).2.2
  · refine (us_lower hr hA hno h0 h1 hu).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hbl := memLp_inner (E := E) b
    have hd := hu.sub hbl
    have l1 := L1_le hd
    have l2 := L1_le hbl
    rw [integral_inner_sq, sqrt_sq (norm_nonneg b)] at l2
    simp only [Pi.sub_apply] at l1
    have hdi := (hd.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).abs
    have hbi := (hbl.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).abs
    refine le_trans ?_ (add_le_add l1 l2)
    rw [← integral_add (by simpa using hdi) hbi]
    refine integral_mono (hu.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).abs
      ((by simpa using hdi : Integrable (fun x ↦ |us r A x - ⟪b, x⟫|) _).add hbi) fun x ↦ ?_
    simp only [Pi.add_apply]
    have := abs_add_le (us r A x - ⟪b, x⟫) ⟪b, x⟫
    rwa [sub_add_cancel] at this

end HalfBound
