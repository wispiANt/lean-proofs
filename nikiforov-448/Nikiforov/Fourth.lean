module

public import Nikiforov.Compression

@[expose] public section
noncomputable section
open Matrix Finset
namespace Nikiforov.Balanced
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
include hz

theorem square_off (a b : ι) (hne : a ≠ b) :
    (reduced z ^ 2) a b = Real.sqrt (z a)*Real.sqrt (z b)*((∑ i, z i)-z a-z b) := by
  rw [pow_two, Matrix.mul_apply]
  have he (i : ι) : reduced z a i * reduced z i b =
      Real.sqrt (z a)*Real.sqrt (z b)*(z i-(if a=i then z i else 0)-(if b=i then z i else 0)) := by
    by_cases ha : a = i
    · subst i
      simp [reduced, vecMulVec_apply, hne.symm, ← pow_two, Real.sq_sqrt (hz a)]
    by_cases hb : b = i
    · subst i
      simp [reduced, vecMulVec_apply, hne, ← pow_two, Real.sq_sqrt (hz b)]
    simp only [reduced, Matrix.sub_apply, vecMulVec_apply, Function.comp_apply,
      diagonal_apply_ne _ ha, diagonal_apply_ne _ (Ne.symm hb), ite_eq_right ha,
      ite_eq_right hb, sub_zero]
    rw [show ∀ x y w : ℝ, x*w*(w*y) = x*y*w^2 by intros; ring, Real.sq_sqrt (hz i)]
  simp_rw [he, ← Finset.mul_sum, sum_sub_distrib]
  simp

def fourthPoly (N S U x : ℝ) :=
  N*(N-x)^2 - 2*(N-x)*S + U + x*((N-x)^2-(N-2*x)^2)

theorem fourth_diag (a : ι) :
    (reduced z ^ 4) a a = z a * fourthPoly (∑ i, z i) (∑ i, z i^2) (∑ i, z i^3) (z a) := by
  let N := ∑ i, z i
  have he (i : ι) :
      (reduced z ^ 2) a i * (reduced z ^ 2) i a =
      z a * (z i * (N-z a)^2 - 2*(N-z a)*z i^2 + z i^3 +
        if a=i then z a*((N-z a)^2-(N-2*z a)^2) else 0) := by
    by_cases h : a = i
    · subst i
      rw [square_diag z hz, ite_eq_left rfl]
      dsimp [N]
      ring
    rw [square_off z hz a i h, square_off z hz i a (Ne.symm h), ite_eq_right h]
    dsimp [N]
    rw [show ∀ x y u v : ℝ, x*y*u*(y*x*v) = x^2*y^2*u*v by intros; ring,
      Real.sq_sqrt (hz a), Real.sq_sqrt (hz i)]
    ring
  rw [show (4:ℕ) = 2+2 by rfl, pow_add, Matrix.mul_apply]
  simp_rw [he, ← Finset.mul_sum, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul]
  simp [fourthPoly, N, ← Finset.mul_sum]

theorem fourth_transfer (a b : ι) (hy : 0 < z b) (h : z b < z a) :
    ∑ i, weight (z a) (z b) (lam z i) (vec z i a) (vec z i b) * lam z i ^ 2 =
      ((∑ i, z i)^2 - ∑ i, z i^2)/2 +
      3 * (((∑ i, z i)-z a-z b)^2 - ((∑ i, z i^2)-z a^2-z b^2))/2 := by
  have hx := hy.trans h
  have hd := sub_pos.mpr h
  calc
    _ = ((reduced z ^ 4) b b / z b - (reduced z ^ 4) a a / z a) / (z a - z b) := by
      rw [power_entry, power_entry, Finset.sum_div, Finset.sum_div,
        ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by unfold weight; ring
    _ = _ := by
      rw [fourth_diag z hz, fourth_diag z hz]
      unfold fourthPoly
      field_simp
      ring

end Nikiforov.Balanced
