module

public import FixedProof.Compose.GaussianTest
public import FixedProof.Compose.GaussianConvolution

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Last.Comp

variable {r : ℕ}

/-- The conditional normalizer uses only the free energy and is common to all rows. -/
noncomputable def normalizedGW (i : Fin r) (a Q : ℝ) (x : Fin r → ℝ) : ℝ :=
  (kap i a Q)⁻¹ * gw a x

theorem normalizedGW_dominated (i : Fin r) {a a' Q Qmax : ℝ} (ha : 0 ≤ a)
    (h : a ≤ a') (q0 : 0 ≤ Q) (qq : Q ≤ Qmax) (x : Fin r → ℝ) :
    normalizedGW i a' Q x ≤ Real.exp (a' * Qmax) * normalizedGW i a Q x := by
  have ha' : 0 ≤ a' := ha.trans h
  have k0 : 0 < kap i a Q := (Real.exp_pos _).trans_le (exp_le_kap i ha q0)
  have k0' : 0 < kap i a' Q := (Real.exp_pos _).trans_le (exp_le_kap i ha' q0)
  have inv_le : (kap i a' Q)⁻¹ ≤ Real.exp (a' * Qmax) := by
    have hq : Real.exp (-a' * Qmax) ≤ kap i a' Q :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left qq (neg_nonpos.mpr ha'))).trans
        (exp_le_kap i ha' q0)
    have := (inv_le_inv₀ k0' (Real.exp_pos (-a' * Qmax))).mpr hq
    simpa only [← Real.exp_neg, neg_mul, neg_neg] using this
  have one_le : 1 ≤ (kap i a Q)⁻¹ := by
    simpa using (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1) k0).mpr (kap_le i ha q0)
  have w : gw a' x ≤ gw a x :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (sum_nonneg fun _ _ => sq_nonneg _))
  unfold normalizedGW
  calc
    _ ≤ Real.exp (a' * Qmax) * gw a x := by
      exact mul_le_mul inv_le w (Real.exp_pos _).le (Real.exp_pos _).le
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (Real.exp_pos _).le one_le) (Real.exp_pos _).le

theorem barP_normalizedGW (i j : Fin r) {a Q : ℝ} (hr : 2 ≤ r) (ha : 0 ≤ a)
    (q0 : 0 ≤ Q) (y : ℝ) :
    barP i Q (normalizedGW j a Q) y = Real.exp (-a * (r / ((r : ℝ) - 1)) * y ^ 2) := by
  have k0 : 0 < kap j a Q := (Real.exp_pos _).trans_le (exp_le_kap j ha q0)
  change barP i Q (fun x => (kap j a Q)⁻¹ * gw a x) y = _
  simpa only [one_div, one_mul] using barP_linear_gaussian hr q0 i j k0 1 1 y

/-- Using a Gaussian majorant of the cutoff datum reduces the lift to two narrower
Gaussian weights. These can be subtracted from the base weight while preserving positivity. -/
theorem normalized_second_difference_nonneg (i : Fin r) {a a₁ a₂ Q Qmax b : ℝ}
    (ha : 0 ≤ a) (h₁ : a ≤ a₁) (h₂ : a ≤ a₂) (q0 : 0 ≤ Q) (qq : Q ≤ Qmax)
    (hb : 0 ≤ b) (x : Fin r → ℝ) :
    0 ≤ normalizedGW i a Q x -
      (1 / (2 * (Real.exp (a₁ * Qmax) + b * Real.exp (a₂ * Qmax)))) *
        (normalizedGW i a₁ Q x + b * normalizedGW i a₂ Q x) := by
  have h1 := normalizedGW_dominated i ha h₁ q0 qq x
  have h2 := mul_le_mul_of_nonneg_left (normalizedGW_dominated i ha h₂ q0 qq x) hb
  have H : 0 < Real.exp (a₁ * Qmax) + b * Real.exp (a₂ * Qmax) :=
    add_pos_of_pos_of_nonneg (Real.exp_pos _) (by positivity)
  have W0 : 0 ≤ normalizedGW i a Q x := by
    unfold normalizedGW
    have : 0 < kap i a Q := (Real.exp_pos _).trans_le (exp_le_kap i ha q0)
    exact mul_nonneg (inv_nonneg.mpr this.le) (Real.exp_pos _).le
  have sumle := add_le_add h1 h2
  rw [sub_nonneg, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg H.le W0]


theorem Wt.add {ι : Type*} [Fintype ι] {W W' : (ι → ℝ) → ℝ} {B B' : ℝ} :
    ∀ {j : ℕ}, Wt j W B → Wt j W' B' → Wt j (fun x => W x + W' x) (B + B')
  | 0, h, h' => fun x => (abs_add_le _ _).trans (by
      rw [add_div]
      exact add_le_add (h x) (h' x))
  | j + 1, h, h' => ⟨fun x => (abs_add_le _ _).trans (by
      rw [add_div]
      exact add_le_add (h.1 x) (h'.1 x)),
    h.2.1.add h'.2.1, fun ν hν => by
      have eq : (fun x => fderiv ℝ (fun y => W y + W' y) x ν) =
          fun x => fderiv ℝ W x ν + fderiv ℝ W' x ν := by
        funext x
        rw [fderiv_fun_add (h.2.1 x) (h'.2.1 x)]
        rfl
      rw [eq]
      exact (h.2.2 ν hν).add (h'.2.2 ν hν)⟩

theorem normalizedGW_wt (i : Fin r) {a B Q Qmax : ℝ} (ha : 0 ≤ a)
    (q0 : 0 ≤ Q) (qq : Q ≤ Qmax) (h : Wt 3 (gw (ι := Fin r) a) B) :
    Wt 3 (normalizedGW i a Q) (Real.exp (a * Qmax) * B) := by
  have k0 : 0 < kap i a Q := (Real.exp_pos _).trans_le (exp_le_kap i ha q0)
  have hq : Real.exp (-a * Qmax) ≤ kap i a Q :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left qq (neg_nonpos.mpr ha))).trans
      (exp_le_kap i ha q0)
  have hinv := (inv_le_inv₀ k0 (Real.exp_pos (-a * Qmax))).mpr hq
  rw [← Real.exp_neg, neg_mul, neg_neg] at hinv
  refine (h.smul (kap i a Q)⁻¹).mono ?_
  rw [abs_of_nonneg (inv_nonneg.mpr k0.le)]
  exact mul_le_mul_of_nonneg_right hinv h.C0

theorem normalizedGW_integrable (i j : Fin r) (Q y : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun g => normalizedGW j a Q (fill i Q y g))
      (Measure.pi fun _ : Fin r => gaussianReal 0 1) := by
  have h : Measurable (fun g => gw a (fill i Q y g)) := by
    unfold gw fill
    fun_prop
  refine ((integrable_const (1 : ℝ)).mono' h.aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ?_)).const_mul (kap j a Q)⁻¹
  unfold gw
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sum_nonneg fun _ _ => sq_nonneg _))

theorem barP_gaussian_difference {a a₁ a₂ Q b k : ℝ} (i j : Fin r) (hr : 2 ≤ r)
    (ha : 0 ≤ a) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (q0 : 0 ≤ Q) (y : ℝ) :
    barP i Q (fun x => normalizedGW j a Q x -
      k * (normalizedGW j a₁ Q x + b * normalizedGW j a₂ Q x)) y =
    Real.exp (-a * (r / ((r : ℝ) - 1)) * y ^ 2) -
      k * (Real.exp (-a₁ * (r / ((r : ℝ) - 1)) * y ^ 2) +
        b * Real.exp (-a₂ * (r / ((r : ℝ) - 1)) * y ^ 2)) := by
  have a0 := normalizedGW_integrable i j Q y ha
  have a1 := normalizedGW_integrable i j Q y ha₁
  have a2 := normalizedGW_integrable i j Q y ha₂
  have e (a') (ha' : 0 ≤ a') :
      (∫ g, normalizedGW j a' Q (fill i Q y g) ∂Measure.pi (fun _ : Fin r => gaussianReal 0 1)) =
      Real.exp (-a' * (r / ((r : ℝ) - 1)) * y ^ 2) :=
    barP_normalizedGW i j hr ha' q0 y
  have sub := integral_sub a0 ((a1.add (a2.const_mul b)).const_mul k)
  simp only [Pi.add_apply] at sub
  unfold barP
  rw [sub, integral_const_mul, integral_add a1 (a2.const_mul b),
    integral_const_mul, e a ha, e a₁ ha₁, e a₂ ha₂]

end Last.Comp
