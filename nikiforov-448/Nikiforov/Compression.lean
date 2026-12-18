module

public import Nikiforov.Balanced
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
noncomputable section
open Matrix Unitary
namespace Nikiforov.Balanced
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def reduced (z : ι → ℝ) :=
  vecMulVec (Real.sqrt ∘ z) (Real.sqrt ∘ z) - diagonal z

omit [Fintype ι] in
theorem symmetric (z : ι → ℝ) : (reduced z).IsHermitian := by
  ext i j
  by_cases h : i = j <;> simp [reduced,vecMulVec_apply,h,Ne.symm,mul_comm]

abbrev lam (z : ι → ℝ) := (symmetric z).eigenvalues
abbrev vec (z : ι → ℝ) (i : ι) : ι → ℝ := ⇑((symmetric z).eigenvectorBasis i)
def overlap (z : ι → ℝ) (i : ι) := (Real.sqrt ∘ z) ⬝ᵥ vec z i

theorem coordinate (z : ι → ℝ) (i j : ι) :
    (lam z i + z j) * vec z i j = Real.sqrt (z j) * overlap z i := by
  have h : reduced z *ᵥ vec z i = (lam z i) • vec z i :=
    (symmetric z).mulVec_eigenvectorBasis i
  rw [reduced, sub_mulVec, vecMulVec_mulVec] at h
  have hd : (diagonal z *ᵥ vec z i) j = z j * vec z i j := by
    simp [mulVec, dotProduct, diagonal_apply]
  have he := congrFun h j
  rw [Pi.sub_apply, hd] at he
  change Real.sqrt (z j) * overlap z i - z j * vec z i j = lam z i * vec z i j at he
  linarith

theorem repeated (z : ι → ℝ) (i a b : ι) (hy : 0 < z b) (h : z b < z a) :
    (lam z i = -z a → overlap z i = 0 ∧ vec z i b = 0 ∧
      weight (z a) (z b) (lam z i) (vec z i a) (vec z i b) ≤ 0) ∧
    (lam z i = -z b → overlap z i = 0 ∧ vec z i a = 0 ∧
      0 ≤ weight (z a) (z b) (lam z i) (vec z i a) (vec z i b)) :=
  poles hy h (coordinate z i a) (coordinate z i b)

theorem power_entry (z : ι → ℝ) (k : ℕ) (a b : ι) :
    (reduced z ^ k) a b = ∑ i, vec z i a * lam z i ^ k * vec z i b := by
  conv_lhs =>
    rw [(symmetric z).spectral_theorem, ← map_pow, conjStarAlgAut_apply, diagonal_pow]
  simp [Matrix.mul_apply, diagonal_apply, vec, lam]

theorem square_diag (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (a : ι) :
    (reduced z ^ 2) a a = z a * ((∑ i, z i) - z a) := by
  rw [pow_two, Matrix.mul_apply, mul_sub, Finset.mul_sum]
  have he : z a * z a = ∑ i, if a = i then z a * z i else 0 := by simp
  rw [he, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : a = i
  · subst i
    simp [reduced, vecMulVec_apply, ← pow_two, Real.sq_sqrt (hz a)]
  simp only [reduced, Matrix.sub_apply, vecMulVec_apply, Function.comp_apply,
    diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h), ite_eq_right h, sub_zero]
  rw [show Real.sqrt (z a) * Real.sqrt (z i) * (Real.sqrt (z i) * Real.sqrt (z a)) =
    Real.sqrt (z a)^2 * Real.sqrt (z i)^2 by ring, Real.sq_sqrt (hz a), Real.sq_sqrt (hz i)]

theorem weight_sum (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (a b : ι)
    (hy : 0 < z b) (h : z b < z a) :
    ∑ i, weight (z a) (z b) (lam z i) (vec z i a) (vec z i b) = 1 := by
  have hx := hy.trans h
  have hd := sub_pos.mpr h
  calc
    _ = ((reduced z ^ 2) b b / z b - (reduced z ^ 2) a a / z a) / (z a - z b) := by
      rw [power_entry, power_entry, Finset.sum_div, Finset.sum_div,
        ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by unfold weight; ring
    _ = 1 := by
      rw [square_diag z hz, square_diag z hz]
      field_simp
      ring

end Nikiforov.Balanced
