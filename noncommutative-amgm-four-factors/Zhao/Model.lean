module

public import Zhao.Dimension

@[expose] public section

/-! The square model and the perturbation used to test the exponent. -/

noncomputable section
namespace Zhao
open Finset InnerProductSpace ContinuousLinearMap RCLike
open scoped MatrixOrder InnerProductSpace
set_option maxHeartbeats 1200000
variable {K : Type} [RCLike K] {n d m : ℕ}

/-- Scale just the flat direction by √z. -/
def scaleFlat (K : Type) [RCLike K] (n : ℕ) (z : ℝ) : Op K n :=
  perp (flat K n) + (Real.sqrt z : K) • proj (flat K n)

def u (K : Type) [RCLike K] (n : ℕ) (z : ℝ) (i : Fin n) :=
  scaleFlat K n z (basis K n i)

def model (K : Type) [RCLike K] (n : ℕ) (z : ℝ) (i : Fin n) := proj (u K n z i)

def coef (n : ℕ) (z : ℝ) := Real.sqrt z * Real.sqrt (1/(n:ℝ))

lemma coef_sq {z : ℝ} (hz : 0 ≤ z) :
    coef n z ^ 2 = z * (1/(n:ℝ)) := by
  rw [coef, mul_pow, Real.sq_sqrt hz, Real.sq_sqrt (by positivity)]

lemma flat_ip (i : Fin n) : ⟪flat K n,basis K n i⟫_K = (Real.sqrt (1/(n:ℝ)) : K) :=
  vec_inner _ _

lemma u_eq (z : ℝ) (i : Fin n) : u K n z i =
    perp (flat K n) (basis K n i) + (coef n z : K) • flat K n := by
  simp only [u, scaleFlat, add_apply, smul_apply, proj, rankOne_apply, flat_ip, smul_smul,
    coef, ofReal_mul]

lemma scale_sym (z : ℝ) (x y : V K n) :
    ⟪scaleFlat K n z x,y⟫_K = ⟪x,scaleFlat K n z y⟫_K := by
  simp only [scaleFlat, add_apply, smul_apply, inner_add_left, inner_add_right, perp_sym,
    inner_smul_left, inner_smul_right, conj_ofReal, proj, rankOne_apply, inner_conj_symm]
  ring

lemma scale_sq (hn : 1 ≤ n) {z : ℝ} (hz : 0 ≤ z) (x : V K n) :
    ‖scaleFlat K n z x‖^2 = ‖x‖^2 - (1-z)*‖⟪flat K n,x⟫_K‖^2 := by
  have he := flat_unit (K := K) hn
  have ho : ⟪perp (flat K n) x,flat K n⟫_K = 0 := by
    rw [← inner_conj_symm, perp_orth he, map_zero]
  simp only [scaleFlat, add_apply, smul_apply, proj, rankOne_apply, norm_add_sq (𝕜 := K),
    inner_smul_right, ho, mul_zero, map_zero, norm_smul, norm_ofReal, he, mul_pow, sq_abs,
    Real.sq_sqrt hz, perp_sq he]
  ring

lemma u_sq (hn : 1 ≤ n) {z : ℝ} (hz : 0 ≤ z) (i : Fin n) :
    ‖u K n z i‖^2 = 1 - (1-z)*(1/(n:ℝ)) := by
  rw [u, scale_sq hn hz, flat_ip, OrthonormalBasis.norm_eq_one, norm_ofReal, sq_abs,
    Real.sq_sqrt (by positivity), one_pow]

lemma model_data (hn : 1 ≤ n) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    Data (model K n z) := by
  refine ⟨fun i => isPositive_rankOne_self _, fun x => ?_⟩
  simp only [model, form, u, scale_sym, OrthonormalBasis.sum_sq_norm_inner_right, scale_sq hn hz]
  exact sub_le_self _ (mul_nonneg (by linarith) (sq_nonneg _))

lemma model_loss (hn : 1 ≤ n) {z : ℝ} (hz : 0 ≤ z) :
    loss (model K n z) (flat K n) = (1-1/(n:ℝ))*z*(1-z) := by
  have he := flat_unit (K := K) hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha (i) : model K n z i (flat K n) = (coef n z : K) • u K n z i := by
    rw [model, proj, rankOne_apply, ← inner_conj_symm, u_eq, inner_add_right, perp_orth he,
      inner_smul_right, unit_ip he, mul_one, zero_add, conj_ofReal]
  have hscale : scaleFlat K n z (flat K n) = (Real.sqrt z : K) • flat K n := by
    simp only [scaleFlat, add_apply, perp_apply, smul_apply, proj, rankOne_apply, unit_ip he,
      one_smul, sub_self, zero_add]
  have hsum : ∑ i, model K n z i (flat K n) = (z : K) • flat K n := by
    calc
      _ = scaleFlat K n z (scaleFlat K n z (flat K n)) := by
        conv_rhs => rhs; rw [← (basis K n).sum_repr' (scaleFlat K n z (flat K n))]
        simp only [model, proj, rankOne_apply, u, scale_sym, map_sum, map_smul]
      _ = _ := by rw [hscale, map_smul, hscale, smul_smul, ← ofReal_mul, Real.mul_self_sqrt hz]
  rw [loss, hsum, norm_smul, norm_ofReal, he, mul_one, sq_abs]
  simp only [ha, norm_smul, mul_pow, norm_ofReal, sq_abs, coef_sq hz, u_sq hn hz, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Zhao
