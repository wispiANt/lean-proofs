module
public import SignBounds.Closed
public import SignBounds.TailApply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Interpolate to any allowed conditional mean before applying (D). -/
@[expose] public noncomputable section
namespace QuadraticSigns.Tail
open Finset
variable {α : Type}

theorem enlarge (A : Finset α) (Y Z : α → ℝ) (w : ℝ)
    (h : ∀ i ∈ A, Y i ≤ Z i) (hY : ∑ i ∈ A, Y i ≤ w) (hZ : w < ∑ i ∈ A, Z i) :
    ∃ Y' : α → ℝ, (∀ i ∈ A, Y i ≤ Y' i ∧ Y' i ≤ Z i) ∧ ∑ i ∈ A, Y' i = w := by
  let t := (w - ∑ i ∈ A, Y i) / ((∑ i ∈ A, Z i) - ∑ i ∈ A, Y i)
  have hd := sub_pos.mpr (hY.trans_lt hZ)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hY) hd.le
  have ht' : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  refine ⟨fun i => Y i+t*(Z i-Y i), ?_, ?_⟩
  · intro i hi
    have h0 := sub_nonneg.mpr (h i hi)
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg ht h0)
    · linarith [mul_le_mul_of_nonneg_right ht' h0]
  · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    unfold t
    rw [div_mul_cancel₀ _ hd.ne']
    ring

theorem variance (A : Finset α) (F K Y : α → ℝ) {s t d μ : ℝ}
    (ha : 0 < A.card) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hf : ∀ i ∈ A, 0 ≤ F i)
    (hf' : ∑ i ∈ A, F i = A.card)
    (hf'' : (1-d)*(∑ i ∈ A, F i^2) = A.card)
    (hk : ∀ i ∈ A, 0 ≤ K i ∧ K i ≤ 4)
    (hc : ∑ i ∈ A, max (K i-1) 0 ≤ A.card*(4*μ))
    (hy : ∀ i ∈ A, 0 ≤ Y i ∧ Y i ≤ s+t*K i)
    (hY : ∑ i ∈ A, Y i ≤ A.card*(9/20-3*d))
    (hw : A.card*s ≤ ∑ i ∈ A, F i*Y i) :
    ∀ v : ℝ, 9/20-3*d ≤ v → v < s →
      (s-v)^2*(1-d) ≤ d*min (v*(s+4*t-v)) (v*(s+t-v)+4*t*(s+4*t)*μ) := by
  intro v hv hvs
  have ha' : (0:ℝ) < A.card := by exact_mod_cast ha
  have hZ : A.card*v < ∑ i ∈ A, (s+t*K i) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    exact lt_add_of_lt_of_nonneg (mul_lt_mul_of_pos_left hvs ha')
      (sum_nonneg (fun i hi => mul_nonneg ht (hk i hi).1))
  obtain ⟨Y',hY',hm⟩ := enlarge A Y (fun i => s+t*K i) (A.card*v) (fun i hi => (hy i hi).2)
    (hY.trans (mul_le_mul_of_nonneg_left hv ha'.le)) hZ
  have hvar : (1-d)*(∑ i ∈ A, (F i-1)^2) = A.card*d := by
    simp_rw [sub_sq, mul_one, one_pow, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, hf', sum_const, nsmul_eq_mul]
    linarith only [hf'']
  have hweight := hw.trans (sum_le_sum (g := fun i => F i*Y' i)
    (fun i hi => mul_le_mul_of_nonneg_left (hY' i hi).1 (hf i hi)))
  exact covariance A F Y' hvs hd hd' ha hweight hf' hm hvar
    (clipped_variance A Y' K hs ht (fun i hi => ⟨(hy i hi).1.trans (hY' i hi).1,
      (hY' i hi).2,(hk i hi).2⟩) hm hc)

end QuadraticSigns.Tail
