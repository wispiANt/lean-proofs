module

public import Nikiforov.TraceSupport
public import Nikiforov.Quartic

public section
open Matrix Finset
namespace Nikiforov.Completion
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

private theorem trace_defect {T : M} (ht : T.IsHermitian) (a b q : ℝ) (D : M) :
    trace (lift ht (defect' a b q) * D) =
      2*a*trace (T*D) + 4*b*trace (T^3*D) - (2+q)*trace (lift ht (g q)*D) := by
  have he : trace (T*D) = trace (lift ht id * D) := by rw [lift_id]
  rw [he, ← lift_pow ht 3, lift_trace, lift_trace, lift_trace, lift_trace,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [defect', id_eq]
  ring

private theorem sum_defect {T : M} (ht : T.IsHermitian) (a b q : ℝ) :
    ∑ i, defect a b q (ht.eigenvalues i) =
      a*trace (T^2) + b*trace (T^4) - ∑ i, |ht.eigenvalues i|^(2+q) := by
  simp only [defect,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,tr_pow ht]

theorem taylor {T A : M} (ht : T.IsHermitian) (ha : A.IsHermitian)
    (h₀ : ∀ i j, 0 ≤ A i j) (hle : ∀ i j, A i j ≤ T i j)
    {a b q : ℝ} (hq : 0 < q) (hb : 0 ≤ b)
    (hm : ∀ t : ℝ, (2+q)*(1+q)*|t|^q ≤ 2*a + 12*b*t^2) :
    (∑ i, |ha.eigenvalues i|^(2+q)) - (∑ i, |ht.eigenvalues i|^(2+q)) ≤
      -(2+q)*trace (lift ht (g q)*(T-A)) + a*trace ((T-A)^2) + 3*b*trace (T^3*(T-A)) := by
  have ht' : T.IsSymm := by simpa [Matrix.IsSymm] using ht.eq
  have ha' : A.IsSymm := by simpa [Matrix.IsSymm] using ha.eq
  have h4 := trace_remainder T (T-A) ht' (ht'.sub ha')
    (fun i j => sub_nonneg.mpr (hle i j)) (fun i j => sub_le_self _ (h₀ i j))
  rw [sub_sub_cancel] at h4
  have h2 : trace (A^2) - trace (T^2) + 2*trace (T*(T-A)) = trace ((T-A)^2) := by
    simp only [pow_two,Matrix.sub_mul,Matrix.mul_sub,trace_sub]
    linarith [trace_mul_comm T A]
  have h := trace_support ht ha _ _ (majorant hq hm)
  rw [sum_defect ht, sum_defect ha, trace_defect] at h
  linarith only [h,mul_le_mul_of_nonneg_left h4 hb,congrArg (a * ·) h2]

theorem low_taylor {T A : M} (ht : T.IsHermitian) (ha : A.IsHermitian)
    (h₀ : ∀ i j, 0 ≤ A i j) (hle : ∀ i j, A i j ≤ T i j)
    {q ρ : ℝ} (hq : 0 < q) (hu : q < 1) (hr : 0 < ρ) :
    ((∑ i, |ha.eigenvalues i|^(2+q)) - (∑ i, |ht.eigenvalues i|^(2+q))) / (2+q) ≤
      -trace (lift ht (g q)*(T-A)) + (1+q)/2 * (ρ/Real.sqrt 2)^q *
      ((1-q/2)*trace ((T-A)^2) + q/(2*ρ^2)*trace (T^3*(T-A))) := by
  let C := (2+q)*(1+q)*(ρ/Real.sqrt 2)^q
  let a := C*(1-q/2)/2
  let b := C*q/(12*ρ^2)
  have hm (t : ℝ) : (2+q)*(1+q)*|t|^q ≤ 2*a + 12*b*t^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (curvature hq hu hr t) (by positivity)) ?_
    unfold a b C
    exact le_of_eq (by field_simp)
  rw [div_le_iff₀ (by positivity : 0 < 2+q)]
  refine (taylor ht ha h₀ hle hq (by unfold b C; positivity) hm).trans (le_of_eq ?_)
  unfold a b C
  field_simp
  ring

end Nikiforov.Completion
