module
public import SignBounds.LinearTangent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace QuadraticSigns
open Finset
variable {n : ℕ}

/-- General restricted mass estimate from a normalized coefficient box. -/
theorem linear_transfer (B : Finset (Cube n)) (C U : ℝ)
    (hc : 0 < C) (hu : 0 ≤ U)
    (hb : 3*(B.card : ℝ) ≤ C*Fintype.card (Cube n)*U)
    (h : ∀ a : Fin n → ℝ, (∑ i, a i^2) = 3 → (∀ i, a i^2 ≤ U) →
      (∑ x ∈ B, lin a x^2) ≤ 3*C*Fintype.card (Cube n)) (a : Fin n → ℝ) :
    (∑ x ∈ B, lin a x^2) ≤ C*(∑ x, lin a x^2) := by
  by_contra! hh
  let b := fun i => ∑ x ∈ B, lin a x * sign (x i)
  let m := ∑ x ∈ B, lin a x ^ 2
  let N : ℝ := Fintype.card (Cube n)
  let s := ∑ i, a i ^ 2
  let t := ∑ i, b i ^ 2
  have hn : 0 < N := by unfold N; positivity
  rw [lin_sq] at hh
  change C*(N*s) < m at hh
  have hs : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have hm : 0 < m := lt_of_le_of_lt (by positivity) hh
  have he : ∑ i, a i * b i = m := by
    unfold b m
    rw [← lin_cross]
    simp only [sq]
  have hab : m^2 ≤ s*t := he ▸ sum_mul_sq_le_sq_mul_sq univ a b
  have ht : C*N*m < t := by
    by_contra! hh'
    linarith [mul_le_mul_of_nonneg_left hh' hs, mul_lt_mul_of_pos_right hh hm]
  have ht' : 0 < t := lt_trans (by positivity) ht
  let z := Real.sqrt (3/t)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z^2 * t = 3 := by
    unfold z
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ ht'.ne']
  let d := fun i => z * b i
  have hd : ∑ i, d i^2 = 3 := by
    simp only [d, mul_pow, ← mul_sum]
    exact hz'
  have hdi (i) : d i^2 ≤ U := by
    have hq := sum_mul_sq_le_sq_mul_sq B (lin a) (fun x => sign (x i))
    have hs (u : Bool) : sign u ^ 2 = 1 := by cases u <;> norm_num [sign]
    simp only [hs, sum_const, nsmul_eq_mul, mul_one] at hq
    change b i ^ 2 ≤ m * B.card at hq
    change 3*(B.card : ℝ) ≤ C*N*U at hb
    have hg : 3*b i^2 ≤ U*t := by
      linarith [mul_le_mul_of_nonneg_left hb hm.le, mul_le_mul_of_nonneg_left ht.le hu]
    simp only [d, mul_pow]
    linarith [mul_le_mul_of_nonneg_left hg (sq_nonneg z),
      congrArg (fun y => U*y) hz']
  have hm' : ∑ x ∈ B, lin d x ^ 2 = z ^ 2 * ∑ x ∈ B, lin b x ^ 2 := by
    simp only [d, lin, mul_assoc, ← mul_sum, mul_pow]
  have hq := h d hd hdi
  rw [hm'] at hq
  have hupper : (∑ x ∈ B, lin b x^2) ≤ C*N*t := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hz)
    change z^2*(∑ x ∈ B, lin b x^2) ≤ 3*C*N at hq
    linarith [congrArg (fun y => C*N*y) hz']
  have hv : t^2 ≤ m * (∑ x ∈ B, lin b x ^ 2) := by
    have hc := sum_mul_sq_le_sq_mul_sq B (lin a) (lin b)
    rw [lin_cross] at hc
    simpa only [sq, t, b, m] using hc
  linarith [mul_le_mul_of_nonneg_left hupper hm.le, mul_lt_mul_of_pos_right ht ht']

namespace Certificate
open Real

theorem kappa_bounds :
    3*kappa ≤ spectrum.P 1 ∧ spectrum.P 1 + 32/375 ≤ 16/5*kappa := by
  have hcal : 0 < slope (14/15) := by linarith [at_d.1]
  have hp : theta < π/2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have hs : 0 < sin theta := Real.sin_pos_of_pos_of_lt_pi theta_pos (by linarith [pi_pos])
  have hl : 365/1000 ≤ theta := by
    have h := Real.one_sub_sq_div_two_le_cos (x := theta)
    rw [theta_cos] at h
    nlinarith [theta_pos]
  have hu : theta ≤ 37/100 := by
    by_contra! h
    have h0 := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2) ≤ 37/100 by linarith [Real.pi_pos]) hp.le h.le
    nlinarith [Real.sin_ge_sub_cube (show (0:ℝ) ≤ 37/100 by norm_num), theta_sin_sq]
  have hs1 : 359/1000 ≤ sin theta := by nlinarith [theta_sin_sq]
  have hs2 : sin theta ≤ 36/100 := by nlinarith [theta_sin_sq]
  have hl' := mul_le_mul_of_nonneg_right
    (mul_le_mul hl hs1 (by norm_num) theta_pos.le) hcal.le
  have hu' := mul_le_mul_of_nonneg_right
    (mul_le_mul hu hs2 hs.le (by norm_num)) hcal.le
  rw [spectrum_one]
  unfold kappa
  constructor
  · linarith only [hu', show (3:ℝ) * ((37/100)*(36/100)*slope (14/15))/2 ≤ P (14/15)
      by norm_num [slope,P]]
  · linarith only [hl', show P (14/15) + 32/375 ≤
      (16:ℝ)/5*((365/1000)*(359/1000)*slope (14/15))/2 by norm_num [slope,P]]

end Certificate
end QuadraticSigns
