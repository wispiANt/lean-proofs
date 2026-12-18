module

public import Nikiforov.Transfer
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

@[expose] public section
noncomputable section
open Matrix Finset Unitary
open scoped Matrix.Norms.L2Operator
namespace Nikiforov.Balanced
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def value (p : ℝ) (z : ι → ℝ) := ∑ i, |lam z i| ^ p

theorem value_cont {p : ℝ} (hp : 2 < p) : Continuous (value (ι := ι) p) := by
  let f : ℝ → ℝ := fun x => |x|^p
  have hf : Continuous f := continuous_abs.rpow_const (fun x => Or.inr (by linarith))
  have hm : Continuous (reduced (ι := ι)) := by
    apply continuous_matrix
    intro i j
    simp only [reduced, Matrix.sub_apply, vecMulVec_apply, Function.comp_apply, diagonal_apply]
    split <;> fun_prop
  have h : Continuous (fun z : ι → ℝ => cfc f (reduced z)) :=
    hm.cfc_of_mem_nhdsSet f (s := Set.univ) (Filter.univ_mem)
      (fun z => (symmetric z).isSelfAdjoint) hf.continuousOn
  convert h.matrix_trace using 1
  funext z
  rw [(symmetric z).cfc_eq, Matrix.IsHermitian.cfc, conjStarAlgAut_apply, trace_mul_cycle]
  simp [value, f, lam]

def grad (p x : ℝ) := p*x*|x|^(p-2)

theorem scalar_support {p : ℝ} (hp : 2 < p) (x y : ℝ) :
    |x|^p + grad p x * (y-x) ≤ |y|^p := by
  by_cases hx : x = 0
  · simpa [grad, hx, Real.zero_rpow (by linarith : p ≠ 0)] using
      Real.rpow_nonneg (abs_nonneg y) p
  have ha := abs_pos.mpr hx
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ |y|/|x|-1 by linarith [div_nonneg (abs_nonneg y) ha.le])
    (show 1 ≤ p by linarith)
  rw [show 1+(|y|/|x|-1) = |y|/|x| by ring, Real.div_rpow (abs_nonneg y) ha.le,
    le_div_iff₀ (Real.rpow_pos_of_pos ha _)] at h
  refine le_trans ?_ h
  have he : |x| ^ p = |x| ^ (p-2)* |x|^2 := by
    rw [← Real.rpow_two, ← Real.rpow_add ha, sub_add_cancel]
  rw [he, grad]
  have hxy : x*y ≤ |x| * |y| := by rw [← abs_mul]; exact le_abs_self _
  have hm := mul_le_mul_of_nonneg_left hxy (show 0 ≤ p*|x|^(p-2) by
    have : 0 < p := by linarith
    positivity)
  have hcancel : |y|/|x| * |x|^2 = |y| * |x| := by field_simp
  have H := congrArg (fun t => p*|x|^(p-2)*t) hcancel
  have hsq := congrArg (fun t => p*|x|^(p-2)*t) (sq_abs x)
  linarith only [hm,H,hsq]

def pair (z u : ι → ℝ) (i j : ι) := ∑ a, vec z i a * vec u j a
def form (u v : ι → ℝ) := ∑ a, ∑ b, v a * (reduced u a b) * v b

theorem pair_sum (z u : ι → ℝ) (i : ι) :
    ∑ j, pair z u i j ^ 2 = 1 := by
  have he (a b : ι) : ∑ j, vec u j a * vec u j b = if a=b then 1 else 0 := by
    simpa only [pow_zero, mul_one, Matrix.one_apply] using (power_entry u 0 a b).symm
  simp only [pair,sq,sum_mul,mul_sum]
  rw [sum_comm]
  have h := ortho z i i
  rw [ite_eq_left rfl] at h
  rw [← h]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp_rw [show ∀ x y s t : ℝ, x*y*(s*t) = x*s*(y*t) by intros; ring, ← mul_sum, he]
  simp

theorem form_pair (z u : ι → ℝ) (i : ι) :
    form u (vec z i) = ∑ j, pair z u i j ^ 2 * lam u j := by
  have he (a b : ι) : reduced u a b = ∑ j, vec u j a * lam u j * vec u j b := by
    simpa using power_entry u 1 a b
  simp only [form, he, pair, sq, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by ring

theorem form_self (z : ι → ℝ) (i : ι) : form z (vec z i) = lam z i := by
  rw [form_pair]
  simp [pair, ortho, ite_pow]

def lower (p : ℝ) (z u : ι → ℝ) :=
  ∑ i, (|lam z i|^p + grad p (lam z i) * (form u (vec z i) - lam z i))

theorem lower_le {p : ℝ} (hp : 2 < p) (z u : ι → ℝ) : lower p z u ≤ value p u := by
  calc
    _ ≤ ∑ i, ∑ j, pair z u i j ^ 2 * |lam u j|^p := by
      apply sum_le_sum
      intro i _
      refine le_trans (le_of_eq ?_) (sum_le_sum (s := univ) fun j _ =>
        mul_le_mul_of_nonneg_left (scalar_support hp (lam z i) (lam u j)) (sq_nonneg (pair z u i j)))
      rw [form_pair]
      simp_rw [mul_add, mul_left_comm (pair z u i _ ^ 2) (grad _ _), mul_sub]
      rw [sum_add_distrib, ← sum_mul, pair_sum, one_mul, sum_sub_distrib, ← mul_sum, ← mul_sum,
        ← sum_mul, pair_sum, one_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      have he (i : ι) : pair z u i j = pair u z j i :=
        sum_congr rfl fun _ _ => mul_comm _ _
      simp_rw [he, ← sum_mul, pair_sum, one_mul]

end Nikiforov.Balanced
